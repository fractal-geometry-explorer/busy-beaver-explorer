# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA

bbchallenge id 133770. One of the six-state holdouts whose halting from blank tape is open (group G11, family **blocks of 4m+1 ones, binary clock**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RA |
| C | 1LD | 1LA |
| D | 1RE | 1LD |
| E | --- | 1RF |
| F | 0RD | 1RA |

## Status

Open. Trusted: the clock test (tick k = 2^k applications of a map on the word, see below). Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `F> 0 0 0`, the 21-step rule at the right end and 8 shift rules (`lean/Rules.lean`, kernel); that every halt passes through `F> 0 0 0` (`lean/HaltPred.lean`, kernel). C: no halt in 30,000,000,000 steps. Tested, not proved: an exact rule for the word (an odometer of binary counters) and an accelerated run through four phase changes, no halt up to a clock of 241 digits (section "The trip map").

## What it does

At each new cell on the right in state B the tape is mostly a list of digits `1^(4m+1) 0` (most of them 0), a big
block of 1s and `0 1 0 1 B>0`. New right cells come in bursts: `... 1^n 0 1 0 1 0 1 1 C>0` becomes
`... 1^(n+4) 0 1 0 1 B>0` in 21 steps (Lean `right_end_grow`), one more cell, then a long pause in which the head goes
to the left end and back. In the middle of a pause the digits look scrambled and the big block is cut into pieces;
at its end the list is (usually) restored and the big block is four 1s longer. The pauses double
(`py/periods.py`, 3·10^10 steps):

```
     459,930       919,858     1,839,714     3,679,426     7,358,850    14,717,698    29,435,394    58,870,786
 117,741,564   235,483,274   470,953,978   941,907,956 1,880,929,872 3,759,931,386 7,519,862,778
```

The first eight are exactly twice the previous one minus 2; the other corrections are −8, 146, −12,570, 0,
−2,886,040, −1,928,358, 6 (the larger ones when digits near the left end change). The number of head reversals per
period doubles exactly too (67,280,896 then 134,561,792 between the records at 487,921,948, 958,875,948 and
1,900,783,903). Each period is presumably one full count of a binary counter with one more digit than the last.

Halting: E (on 0) follows only D on a 0; D after C or D (moving left) gives E the 1 they wrote, so the only way in is
F on a 0 moving right: `F> 0 0 0` (Lean `halt_ctx`; the converse, that nothing else halts two steps later, `halt_iff_2`). Near misses `F> 0 0 1` at steps 257, 11,457, 16,839,809 and
2,371,684,619 (the only ones up to that step; `forbid` with `FROM`), each just after a long block was written at the
very left end: `1^54 F>0 0 1 0 1 0 1 ...` at the last one. The halt is the same picture with one more 0.

An exact rule for the word was found later (next section); the paragraph below is the earlier state.

No exact rule for a period was found. A finite-automata-reduction search
(`../1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/c/far.c`) finds no certificate with at most 6 DFA states on either
side.

## The clock (test)

Seen at the visits of the right end in state C on a 0, the tape is `W 1^(4n+1) 0 1 0 1 1 C>0`: a block of 4n+1 ones near the right end, n
growing by one per visit along a phase, and a word W further in. The clock test of the clock family
(`../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py`, the general form: any end of the tape, a prefix, a repeated unit) fits:
From the visit at step 16,962,494 (n = 8) the word at each later visit of the phase is the word at the one before after 2^k applications of one base map, up to 2^14 applications (the visit at step 252,438,652). So this is the clock structure of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (tick k = 2^k
applications of a map on the word), checked by running the machine, not proved.

It is not yet proved: the step from one visit to the next is not the template of
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` (sweep the block into 0s, one trip into the
word, the smaller ticks, merge). Here the head works through the block itself like a binary counter before it goes
into the word, so the induction needs a different decomposition of the tick.

`TMRUN=./tmrun python3 ../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA R C 2400000000 16962494 0 110101 1111 16`

## The trip map (exact rule, tested) and the phases

Between two increments of the clock the tape is `W | 1010 g_0 ... g_(n-2) 111 01010`, head on the last cell of `W` in
state A, moving left. `g_i` is `1110` if bit i of the trip index k is 1 and `1111` if not: the right part is a plain
binary counter. Tick n is the 2^(n-1) trips k = 0 .. 2^(n-1)-1; after the last one the counter overflows, the head
visits a new cell (`W 0 1^(4n+1) 0 1 0 1 1 C>0`) and tick n+1 starts. A trip runs inside `W` and comes back in state B.
(Cut log of tick 22: 2^21 entries in A, 2^21 exits in B.)

**One trip, on a word of blocks 4m+1.** Number the blocks of `W` from the right, starting at 0. A block at an odd
position that is longer than one cell is a *separator*. Between separators the blocks form one binary counter of
fixed width: the blocks at even positions are runs of one-bits (4e+1 cells are e ones) and the single 1s between them
are zero-bits, most significant bit on the left. A trip adds one to the rightmost counter. A counter that is all
ones (a single block) goes back to zero, and the separator on its left, of 4m+1 cells, makes the machine add one
2^(m-1) times to the counter on its left; that counter passes its own carries on in the same way. So the word is an
odometer of binary counters, and any number of trips is done by arithmetic (`py/tripmap.py`, `cap` and `adv`). The
rule was read off the table (the leftward scan in states A/C/D turns back at the first single 1 at an odd position;
on the way back each separator bounces the head 2^(m-1)-1 times) and then tested: 19,816 of 19,816 random words
(184 more run off the left end), and all 2,097,141 trips of tick 22 that do not touch the first block. Separators of
4m+2 cells pass 2^m (tested the same way, except directly before a final single 1); a block of any other length
is treated as a wall and the trip that reaches it is run on the machine.

**Phases.** When the leftmost counter is all ones and the carry reaches the first block, the trip can come back in
state D instead of B. The head then enters the clock in the wrong state, and word and clock merge: the machine eats
the low bits of the clock into the word and goes on with a longer word and a shorter clock (a new phase). This
happened in ticks 8, 19 (steps 9,362 and 14,720,768 on, both inside the plain run) and next in tick 37, trip
8,631,884,874: the word is `1^101 0 1^2 0 1^41`, the real machine started from that configuration is back in the
form above after 512,986 steps, at tick 23, trip 526,848 (= the old trip index without its low 14 bits) with a word
of 62 blocks. `tripmap.run` follows this: arithmetic for the trips, the real machine for a trip that reaches a wall
and for the phase change, then it reads word and clock off the tape again.

| phase ends in tick | at trip | word before the event | back in form after | new tick |
|---|---|---|---|---|
| 19 | 37,810 | `33, 2, 37` | 119,632 steps | 7 |
| 37 | 8,631,884,874 | `101, 2, 41` | 512,986 steps | 23 |
| 59 | 72,700,980,143,610,368 | `191, 2, 49` | 1,464,126 steps | 43 |
| 90 | 5,526,497,599,054,645,704,015,945 | `353` | not within 2·10^10 steps | |

No halt up to there (tick 89 alone is 3·10^26 trips, each some hundreds of steps). In tick 90 the form with a blank
tape right of the clock does not come back within 2·10^10 steps, so `tripmap.run` stops there.

What happens there was found afterwards (tools not in this folder yet; notes and scratch tools in the project files,
`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/NOTES.md`): the machine keeps the same protocol at a cut further right. A
new clock `1010 g...` grows through the old one, one group per overflow, and its tail is the rest of the old clock
instead of `111 01010`. A clock with any tail counts by plain binary increments (3,000 random clocks and tails run on
the machine, 0 wrong); only the carry out of its last group depends on the tail. A second driver built on this (the
right part alone is run on the machine at each carry into the tail) reproduces the same 27 visits and goes on: the
phases end with one-block words `1^353`, `1^361` (clock of 90 and 91 groups) and `1^953`, `1^961` (239 and 241
groups, about 10^72 trips), with no halt. After that the tape is a word, a clock of 90 groups and 484 alternating
pairs `10`; the carry into those pairs takes about 2^242 steps of the machine (measured law on small cases) and
builds a new clock at the far right, with the old clock left inside the word. Following that needs old clocks inside
the word to be handled as counter stages; this is where the work stops now.
A first attempt that stopped the trip at the word's right edge reported a halt in tick 37; that was an error of
the harness (the head leaves in state D and the run was continued on blank cells), which is why `c/trip.c` reports
the state in which the head leaves.

Checks (`py/test_tripmap.py`, all against the machine): the rule on 3,000 random words; `cap`/`adv` against
trip-by-trip runs on words with walls; the accelerated run against the machine at all 27 visits between steps 21,020
and 2.6·10^8, which includes the phase change of tick 19; the phase change of tick 37 and the visit after it.

## Files

- `py/tripmap.py` (the rule `trip_model`, the arithmetic `cap`/`adv`, the driver `run`), `py/test_tripmap.py`, and the tools they call: `c/trip.c` (one trip, or any run up to the next new cell on the right, from a given configuration), `c/resync.c` (run from a configuration until the tape is again word | clock), `c/visits.c` (tapes at the visits of the right end). `for f in trip resync visits; do gcc -O2 -o c/$f c/$f.c; done; cd py && python3 test_tripmap.py` prints `TRIPMAP_OK` (about a minute); `python3 tripmap.py 100` prints the phases up to tick 90.
- `lean/HaltPred.lean` (every configuration that halts after exactly k more steps, k = 1, 2, 3, both directions) is written by
  the batch's generator: `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 1 2 3 > lean/HaltPred.lean`.
- `lean/rules.py` writes `lean/Rules.lean` (the halting context, the right-end rule and the shift rules, proved by
  `bbtools.symtm`): `cd lean && python3 rules.py > Rules.lean`.
- `py/periods.py` (shared by the three digit machines of the batch): `tmrun M 3e10 records 100000 > rec.txt;
  python3 py/periods.py rec.txt B` prints the steps between records and the corrections to doubling.
- The near-miss search: `FROM=20000000 ./forbid M 3e10 F:001` with `c/forbid.c` of
  [`../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`](../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c).

## Next steps

Prove the clock: find how one tick decomposes (the counter inside the block, then the trips into the word) and
write the induction for it, as `lean/Clock.lean` does for the machines of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`;
with it the accelerated simulator of that folder could follow the run. Before that:

Write one period as a rule: the left part is a counter whose full cycle is a period; find its digits (the scrambled
middle of a period is that counter written over the list and the big block) and the one-step rule of the counter
from the shift rules, then check it against the period table above and simulate far ahead. The question for
halting is what the left end looks like at the start of each period.

## Pages

- [`pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 1e10 F 3
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`](../1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

<!-- end of related machines -->

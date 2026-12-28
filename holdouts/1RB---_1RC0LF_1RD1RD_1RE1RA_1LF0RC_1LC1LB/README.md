# 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB

bbchallenge id 43527. One of the six-state holdouts whose halting from blank tape is open (group G11, family **blocks of 3m+2 ones, binary clock**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1RC | 0LF |
| C | 1RD | 1RD |
| D | 1RE | 1RA |
| E | 1LF | 0RC |
| F | 1LC | 1LB |

## Status

Open, but a halt looks very unlikely: no halt in more than 2^2026 (about 10^609) steps on lists of blocks, by rules proved in Lean for the same table (next section). Trusted: the clock test (tick k = 2^k applications of a map on the word, see below). Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `C> x 1 1` and 12 shift rules (`lean/Rules.lean`, kernel); that every halt passes through `C> x 1 1` (`lean/HaltPred.lean`, kernel). C: no halt in 1.5·10^12 steps, through the end of phase 5.

## The whole run on lists of blocks (26 December 2026)

[`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/README.md) is the same table with other state names, and its exact map on lists of blocks fits this machine too. Lean proves (`twin_halts` in
`../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/lean/Twin.lean`, kernel only): **this machine halts from blank tape if and only if that table halts from the round tape `3 2 1`**, which is this machine's tape at step 25 (state D on the first blank right of it).
So the two call rules proved there (`lean/Calls.lean`) hold here for every block size:

| the list ends in | one call does |
|---|---|
| `x, 6m+5` | `x+6, 5^m`, and nothing happens further left |
| `w, 6m+2` | two calls on the list without the last block, then that block becomes `2, 5^m` |

A round is one call, and it appends a block of 2. This covers the blocks of length 0 mod 3 on which the word model below stops: the simulator handles them cell by cell in a small window.

`py/block_run.py` runs it. `check`: all 61 rounds between steps 25 and 4,918,545 agree with the machine. From there it followed **14,721 rounds, more than 2^2026 (about 10^609) steps, with no halt**, in 23 minutes. The word model below had reached 10^20 steps, and
DeepMind state 10^45.9.

**The head is always rebuilt the same way.** Once the list has grown a little, each cycle rebuilds the left end in the same three rounds, `12 5 5 8 2 8 … → 3 5 5 5 5 8 2 2 …`, `3 11 5 5 8 … → 15 5 5 8 …`, and `15 5 5 8 2 2 … → 12 5 5 8 2 2 …`; the last one
also uses up the blocks of 2 at the right end. 41 cycles were seen, and after each the list agrees with the one before on a longer and longer left part, 2,367 blocks after the last. In the ten cycles before round 1,036 the calls made on the rebuilt list (once it has 50 blocks again) never reached
further left than its 14th, 2nd and 50th block in the three rounds, always the same.

**The calls that come back are the same too** (`block_run.py arrivals 60`). In a rebuild round, calls started further right get through to the first K blocks a fixed number of times, and from some rebuild on both that number and the number of calls asked for stay the same, whatever the rest of the list is:

| K | times calls get through to the first K blocks | calls asked for there, in all | the same since round |
|---|---|---|---|
| 52 | 41 | 2^33 | 1,037 or before |
| 100 | 101 | 2^68 | 1,037 or before |
| 150 | 197 | 2^98 | 1,037 or before |
| 200 | 354 | 2^135 | 1,204 |
| 300 | 754 | 2^212 | 1,652 |
| 500 | 2,683 | 2^366 | 3,306 |

(Seen in 12 rebuilds, rounds 1,037 to 5,217; powers rounded down.)

**An induction along the list does not work as it stands.** The idea was: if the first K blocks are the fixed ones, they are rebuilt the same way, whatever stands to the right of them. That is false. The first K fixed blocks followed by n
blocks of 2 (`block_run.py surplus 20 26 32 44 60`, n = 0 to 119):

| K | first round halts |
|---|---|
| 20 | for every n from 22 on |
| 26, 32 | for no n |
| 44 | for every n from 59 on |
| 60 | for every n from 75 on |

Lean checks one of these: 20 fixed blocks and 23 blocks of 2 halt after 2,461,508 steps (`fixed_part_halts'`, `../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/lean/FixedPart.lean`, `native_decide`). With 26 fixed blocks, `8 2 2 2 17` and 23 blocks of 2 halt after 121,293,457 steps, cell by cell
(`../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/c/from_list.c`). So no number of fixed blocks up to 60 is enough by itself.

**What is different in the run.** Those lists have far more blocks of 2 at the end than the run can build up. n blocks of 2 make 2^n calls on the list in one round, the run adds one block of 2 per round, and the head is rebuilt as soon as the calls get through. So a rebuild always comes
at the first n that is large enough, and it uses the blocks of 2 up. Lists that start without a surplus (K fixed blocks, 4 to 24 random digit blocks and a 5) almost never halt (`block_run.py settled K SECONDS`, 200 rounds each):

| K | lists | halt | times the head was rebuilt |
|---|---|---|---|
| 5 | 1,914 | 6 | 9,745 |
| 6 | 2,459 | 12 | 26,345 |
| 9 | 2,021 | 1 | 15,524 |
| 12 to 30 | 6,478 | 0 | 40,606 |

**What a halt needs.** Count how many calls the first j blocks take before the head is reached, as a power of 2 (`block_run.py capacity 90`). Right after a rebuild this number climbs along the first two thirds of the list, about 0.7 per block, and falls along the last third, where the new blocks are:

| round | blocks | highest | lowest after that | highest / blocks | lowest / blocks |
|---|---|---|---|---|---|
| 404 | 203 | 88 | 60 | 0.43 | 0.30 |
| 909 | 442 | 205 | 121 | 0.46 | 0.27 |
| 1,389 | 670 | 313 | 257 | 0.47 | 0.38 |
| 1,930 | 948 | 432 | 259 | 0.46 | 0.27 |
| 2,827 | 1,359 | 620 | 474 | 0.46 | 0.35 |
| 3,860 | 1,882 | 835 | 611 | 0.44 | 0.32 |
| 5,217 | 2,498 | 1,141 | 857 | 0.46 | 0.34 |
| 6,065 | 2,896 | 1,335 | 995 | 0.46 | 0.34 |

A second call on the head in the same round, which every halt seen needs, comes only if it falls to 0. In rebuilds with 300 to 1,300 blocks the last column spreads from 0.27 to 0.40. In the nine rebuilds with 1,882 to 6,063 blocks it stays between 0.31 and 0.35 (from round 7,066 on read off
the length at which the next rebuild came). So the spread shrinks as the list grows, as for a sum of many small independent parts.

**Odds** (rough, not a proof). The fall would have to be about four times as large as it is, which is more than 25 times the spread now, and the spread shrinks. That puts a halt well below 10^-20. The new blocks at the end depend on the binary digits of the number of calls made,
and nothing proved here excludes digits that make a long fall. That is the open step, and it is of the same kind as for other counters whose digits look random.

An earlier version of this section rested the odds on a test in which halts got rarer with K. That test started with up to 30 blocks of 2, so it measured the surplus and not the run.

## What it does

At each new cell on the right in state E the tape is `1^(3a) 0 1^(3m1+2) 0 ... 1^(3mk+2) 0 E>0`: a number a and a
list of numbers m (`py/blocks.py`), most of them 0, 1 or 2, ending in a 2 and a run of 0s that grows by one at each
record. The run goes in **phases**. Inside a phase the steps between records double (d(k+1) = 2·d(k) + c, |c| ≤ 400
in phases 2–4), one 0 is appended and a disturbance (a 3 or a 4) walks one number to the left per record. When it
reaches the front, a changes from 4 to 1, then the front reads `1 3`, then a = 5, and the next record ends the phase
after a visit to the left end. Phase ends seen: steps 142,951,915, 776,063,293, 1,601,996,125 (a = 5 at 106,838,677,
567,646,766 and 1,331,610,646). Phase 4 (from step 1,602,340,776):

```
step             steps since last  a  numbers (cut after 23)
   2,308,202,496     352,930,955   4  1 1 2 0 0 1 1 3 1 0 1 1 1 2 1 1 1 1 2 1 2 1 3 ...
   3,014,064,227     705,861,731   4  1 1 2 0 0 1 1 3 1 2 1 1 2 1 1 1 1 2 1 2 1 3 1 ...
   4,425,787,802   1,411,723,575   4  1 1 2 0 0 1 3 1 1 2 1 1 2 1 1 1 1 2 1 2 1 3 1 ...
   7,249,234,961   2,823,447,159   4  1 1 2 0 0 3 1 1 1 2 1 1 2 1 1 1 1 2 1 2 1 3 1 ...
  12,896,129,288   5,646,894,327   4  1 1 2 0 2 1 1 1 1 2 1 1 2 1 1 1 1 2 1 2 1 3 1 ...
  24,189,918,303  11,293,789,015   1  1 1 1 1 2 0 0 1 1 1 1 1 2 1 1 2 1 1 1 1 2 1 2 ...
```

A run of 2.2·10^11 steps followed phase 4 to its end as the earlier phases foretold: a = 1 with `1 3` behind it at
step 46,777,495,938, a = 5 at 91,952,651,237, a visit to the left end at 113,640,626,946 and the phase-ending record at
136,228,769,152. The corrections c to exact doubling repeat from phase to phase: phase 4 has 177, −347, 93, 113, 9,
93, −179, 197, −179, 113, 9, 9, 361, −395, 29; phase 5 (from step 136,229,099,606) starts with five records more
(c = 29, 221, 241, 9, 9) and then repeats 177, −347, 93, 113, 9, 93, −179, 197, −179, 113, 9 up to step
222,918,842,017. Its records are 7.7 times longer than the matching ones of phase 4 (21,164,703 against 2,757,407 steps at c = 177), so if it keeps doing so phase 5 ends near 10^12 steps (an extrapolation).
A plain run of 1.5·10^12 steps (`tmrun M 1500000000000`, about 2 hours) did not halt. Read every 2·10^10 steps, the
visited width stays at 516 to 520 cells from 5·10^11 to 10^12 and jumps to 600 by 1.18·10^12, as it jumped from 439 to
492 at the end of phase 4, so phase 5 ended between 1.0·10^12 and 1.18·10^12 steps without the halting context.

Halting: A follows only D on a 1, D only C (which writes 1 and moves right), so the machine halts exactly from
`C> x 1 1` (Lean `halt_ctx`, `halt_ctx'`; also `halt_ctx_E` from `E> 1 0 1 1`; the converse, that nothing else halts two steps later, is `halt_iff_2` in `lean/HaltPred.lean`). C is entered from B on 0, E on 1,
F on 0. In 10^9 steps F never had `0 1` under it (nor B `0 x 1 1` ahead); in 10^10 steps E had `1 1 1 0` ahead 28
times, never `1 x 1 1`. Inside a phase nothing comes near; a phase end, where the left end is rewritten, is where it
would have to happen.

No exact rule for the carry was found. A finite-automata-reduction search
(`../1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/c/far.c`) finds no certificate with at most 6 DFA states on either
side.

## The clock (test)

Seen at the visits of the right end in state C on a 0, the tape is `W (0 1 1)^n 0 C>0`: n digits 0 (blocks `1^2`) at the right end, n
growing by one per visit along a phase, and a word W further in. The clock test of the clock family
(`../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py`, the general form: any end of the tape, a prefix, a repeated unit) fits:
From the visit at step 1,603,719,355 (n = 1) the word at the visit with n = k+2 is the word at the one before after exactly 2^k applications of one base map (the run of the machine from the visit with n = 1 to the next), for k = 0, ..., 8 (up to 256 applications). So this is the clock structure of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (tick k = 2^k
applications of a map on the word), checked by running the machine, not proved.

It is not yet proved: the step from one visit to the next is not the template of
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` (sweep the block into 0s, one trip into the
word, the smaller ticks, merge). Here the head works through the block itself like a binary counter before it goes
into the word, so the induction needs a different decomposition of the tick.

`TMRUN=./tmrun python3 ../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB R C 2400000000 1603719355 0 0 110 10`

## The word is a binary down-counter (exact rule, tested)

Cut the tape between the word `W` and the clock (`c/cut.c` logs the crossings). The head crosses in a fixed cycle,
and once per cycle it enters `W` in state F with `1 0100 (100|101)^k 101` to its right: a plain binary number `c`
of `k` bits, least significant first. One cycle is `W -> g(W)`, `c -> c + 1`; when `c` is all ones the next cycle
makes a record and `k` grows by one. So a record at clock length k is 2^k applications of `g`, which is the clock
test above.

`g` is a binary decrement (`py/word_model.py`). Call 3 cells a slot, so the 0s of
`1^(3a) 0 1^(3m1+2) 0 ...` sit on slots. Scan the 0s from the right with a quota `Q`, starting at `Q = 2`:

- each lattice position passed (2 slots) costs one unit of quota, down to 0;
- a position reached with `Q = 0` is a digit: 1 if a 0 is there, 0 if not;
- where the gap to the next 0 is odd, the lattice switches at the left end of the gap and `Q := max(Q + 1, 2)`.

`g` clears the first set digit and sets every empty digit passed. The digit positions do not move. The "disturbance
that walks left one number per record" is the highest digit changed after 2^k decrements.

Tested, not proved: `py/test_word_model.py` runs the machine on random words (blocks `m` from 0 to 8); the model and
the machine agree on every word where the scan finds a set digit (46,984 of 46,984 in the first test, 15,646 of
15,646 in the test as committed). On the other words the scan reaches the left end:

- `a` even and `Q <= a/2` at the leftmost 0: the digits under the first 0 are created, all set, and the new word
  starts `1 | 1 1 ...`. The real run does this at `a = 4`, `Q = 1`.
- `a` odd: the top of the word leaves the form `3m+2` (it moves to another residue mod 3). The real run does this at
  `a = 5`, `Q = 1`, exactly 4·2^K cycles after the event above (K = number of digits); 2^K cycles later a third
  event restores the regular form with `a = 4` and rewrites the far tail. That is one phase.
- **Every halt found from a random word is at a left-end event with a large quota** ((a, Q) = (1, 2 or more),
  (2, 4+), (3, 3+), (4, 4+), (5, 4+), (6, 5+), (7, 4+), (8, 7+), (9, 6+)); none was found away from the left end
  in 60,000 words. In the real run the word starts `a | 1 1 2 0`, which makes the quota at the left end one less
  than the quota at the fifth 0. A proof that the machine never halts would have to show that this stays 2, and
  that the three left-end events keep the prefix.

`py/accel.py` uses this to skip `min(value of W, 2^k - 1 - c)` cycles at once and simulates everything else step
by step. It gives the same tapes as the plain run at every checkpoint tried (every 50 cycles to 17,000 cycles and every 500 to 120,000 cycles,
about 10^10 steps). It ran to about 2^63 cycles (more than 10^20 steps, since no cycle is shorter than about 100 steps)
without a halt, with the tape 1,286 cells wide. There it stops gaining: blocks of length 0 mod 3 appear at the right end of the word, next to a
clock of 62 bits, and the model above does not cover them. A blind search for a finite scan over all block lengths
1 to 9 found 459 suffix classes and no closed table, so the other residues need a rule of their own.

## A long proved run (27 December 2026)

**No halt in the first 2^4,000 steps** (more than 10^1,204), proved in Lean with `native_decide` (`runs_far`, `lean/LongRun.lean`, 7 minutes,
1 GB). The block-list simulator had reached 2^2026 steps (computed, not proved), and Lean 10^10.

The run does not use the block lists. It is the program of `tools/lean/TM/Stream.lean`, which is proved for every machine and gets no rules:
it cuts the tape into blocks of 8 cells, follows the states in which the head crosses each cut, and repeats whole cycles of crossings at once. The
[README](../1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/README.md) of `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` says how. The settings matter here: with 8 cells and guesses that look 12 crossings back
it runs far, while most other settings are stuck early.

This is a bound. Whether the machine ever halts stays open.

## Files

- `lean/HaltPred.lean` (every configuration that halts after exactly k more steps, k = 1, 2, 3, both directions) is written by
  the batch's generator: `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB 1 2 3 > lean/HaltPred.lean`.
- `lean/rules.py` writes `lean/Rules.lean` (the halting context and the shift rules, proved by `bbtools.symtm`):
  `cd lean && python3 rules.py > Rules.lean`.
- `py/block_run.py`: the run on lists of blocks, with `../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/py/blocksim.py`.
- `py/word_model.py`, `py/test_word_model.py`, `py/accel.py`, `c/wordstep.c`, `c/cycle.c`, `c/cut.c`: the decrement rule, its
  test against the machine, and the accelerated run (`gcc -O2 -o c/wordstep c/wordstep.c; gcc -O2 -o c/cycle c/cycle.c;
  cd py && python3 test_word_model.py && python3 accel.py acc 100000`).
- `py/blocks.py`: the records as number lists, `tmrun M 3e10 records 100000 > rec.txt; python3 blocks.py rec.txt 40`.
- `../1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/py/periods.py rec.txt E`: the steps between records.
- The near-miss counts come from `c/ctxcount.c` and `c/forbid.c` in
  [`../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`](../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c).

## Next steps

Prove the clock: find how one tick decomposes (the counter inside the block, then the trips into the word) and
write the induction for it, as `lean/Clock.lean` does for the machines of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`;
with it the accelerated simulator of that folder could follow the run. Before that:

Write the carry as a transducer on (number, carry) from the block crossings, check it on the tables above, and work
out exactly what a phase end does to the front of the list (a = 4 → 1 → `1 3` → 5 → end); an exact rule for both
would give an accelerated simulator through many phases and say whether `C> x 1 1` can ever be written.

## Pages

- [`pages/holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/explainer.html`](../../pages/holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/explainer.html)
- [`pages/holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/proof-status.html`](../../pages/holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/lean/check.sh
holdouts/1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/lean/check_long.sh     # the long run with compiled code (7 minutes, 1 GB)
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB 100000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB 1e10 E 4
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](../1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/README.md): rename A→F, B→D, C→E, D→A, E→B, F→C; it is this table started in state D

<!-- end of related machines -->

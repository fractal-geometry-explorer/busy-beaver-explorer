# The halving-cascade trio: one exact driver, three different irregular ends

Three holdouts build the same cascade of blocks `B, B/4, B/4, B/8, B/16, …` behind a block `(10)^B` that grows at the
left end of the tape:

| name below | machine | bbchallenge id |
|---|---|---|
| X | `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | 129932 |
| Y | `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 28668 |
| Z | `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | 111043 |

Y and Z differ in three transitions; X looks unrelated at the level of the tables. Item 29 of
`/mnt/project-files/leads-50-20261205/LEADS.md` asked whether X and Y are twins (one decode for both). Z was added
because its tape shows the same cascade.

**Result, in one paragraph.** None of the three is decided. They share an exact *driver*: the first five blocks of the
tape (sizes about B, B/4, B/4, B/8, B/16) repeat the same shape every 64 sweeps and grow by exactly 64, 16, 16, 8 and
4 cells per 64 sweeps, in all three machines, through 10^10 steps (about 42,000 to 51,000 sweeps each). The sweep
that the driver sends past its last block follows one 16-sweep pattern, the same in all three: 13 of every 16 sweeps
turn back inside the driver, 3 go on into the rest of the tape. What those 3 do there differs from machine to machine,
so the three runs are different. (Section 7: they are nevertheless runs of one core table, which six more holdouts
share; only the far end of the tape differs.) The halting question lives
entirely in that rest of the tape (the "irregular end"): each machine can halt only when a rightward sweep enters a run
of at least three 0s from its left end, and in 10^10 steps no sweep ever does.

## 1. How a sweep moves (proved rules)

All three machines are back-and-forth sweepers on tape that is almost everywhere alternating (`1010…`). Reading the
tables:

* **X.** Moving right, the head is in A, B or C. B and C cross copies of `10`, and every copy swaps them (`B> 1 0` →
  `0 1 C>`, `C> 1 0` → `0 1 B>`); A and B cross `01` the same way. So a rightward sweep leaves a block `(10)^n` in
  B or C according to the parity of n: it reads off the parities of the block sizes, which is what makes the sizes
  halve from block to block. The sweep turns back when A reads a 1 or C reads a 0.
* **Y and Z.** The same with A and F crossing `01` (`A> 0 1` → `1 0 F>`, `F> 0 1` → `1 0 A>`).

Lean, kernel only (no `native_decide`), for every count and every tape around: the rightward shift rules (`shift_r_…`, `a_r_0101`) and the
parity rules `parity_…` in each machine's `lean/Rules.lean`, next to the leftward rules that were there before.

## 2. Where a halt can happen (proved rules plus reading the table)

* **X** halts only on E reading 1. E reads a 1 only after `C> 0 0 1` (C0 → 0RD, D0 → 1RE). C is entered only from B
  reading 0, so the sweep must be moving right into a run of at least three 0s ended by a 1: `B> 1 0 0 0 1` or
  `A> 0 0 0 0 1`. Both are proved to reach E on a 1 (`halt_B_wall3`, `halt_A_wall4`).
* **Y** halts only on D reading 1, which needs `B> 0 0 1`; B is entered only from A reading 0, so `A> 0 0 0 1`
  (`halt_A_wall3`).
* **Z** halts only on D reading 1, which needs `C> 0 1` with C entered from B on 0 and B from A on 0: again
  `A> 0 0 0 1` (`halt_A_wall3`).

Runs of three or four 0s ("walls") exist: in the irregular end of each machine they are hit from the right about
155,000 (X), 113,000 (Y) and 169,000 (Z) times in 10^10 steps, by the leftward sweep, which bounces off them. A head moving
right steps onto a run of three or more 0s **never** in X and Z, and twice in Y (once in D, once in F, the wrong
states for a halt), in 10^10 steps (`py/cascade.py`, mode `walls` of `c/cascade.c`). Runs of exactly two 0s are
entered from the left all the time (about 250,000 to 550,000 times), harmlessly.

## 3. The driver (measured exactly on runs; the first two blocks are proved in section 6)

Write the tape at the end of each sweep (the second of the two left extensions it makes) as its list of defects: a
defect is a doubled bit, `00` or `11`, and between defects the tape alternates. The long alternating stretches are the
blocks. From step 2·10^7 to step 10^10:

| | blocks taken | period of their shape (sweeps) | growth per period (cells) | at step ≈10^10 |
|---|---|---|---|---|
| X | first 3 / 4 / 5 | 16 / 32 / 64 | 16,4,4 / 32,8,8,4 / 64,16,16,8,4 | 53,804 13,456 13,455 6,768 3,370 |
| Y | first 3 / 4 / 5 / 6 | 16 / 32 / 64 / 128 | as X / 128,32,32,16,8,**8** | 43,868 11,004 10,960 5,478 2,740 2,893 |
| Z | first 3 / 4 / 5 | 16 / 32 / 64 | as X | 53,800 13,426 13,428 6,712 3,391 |

"Period" means: the list of defects up to the k-th block, with the block sizes left out, repeats exactly with that
period at every one of the tens of thousands of sweeps, and the k block sizes grow by the stated amounts over every
period, without exception. So the first block gains 1 cell per sweep, the next two 1/4, then 1/8 and 1/16: a binary
counter whose digit j is advanced once every 2^j sweeps and stored as the length of a block. Y has a sixth exact block
that grows at 1/16 like the fifth. In X and Z the sixth block grows at 1/32 and is exact only later: from step 3·10^9
on, seven blocks are exact in both, with period 1,024 and the same growth (…, 32, 24 per 1,024 sweeps: the seventh
grows at 3/128, so it is already part of the irregular end's input). The exact part gets longer as B grows.

The driver is the same in all three machines at the level of sweeps: the number of defects left of the point where
each sweep turns back follows the same 16-sweep pattern, `14, 8, 9, 8, 5, 11, *, 8, 5, *, 8, 8, 14, 8, *, 8`, at every
sweep (`*` = the sweep goes past the driver). These are the same numbers in all three machines although their defects
are made of different words. Exactly 3/16 of the sweeps leave the driver.

## 4. The irregular end (measured; not understood)

Past the driver the tape is a growing heap of shorter blocks (tens to a few hundred cells) and walls. It receives 3 of
every 16 sweeps and how deep they go is spread out: in X a sweep passes 30 defects with frequency 0.085, 100 with
0.012, 150 with 0.004; Y and Z have similar but different tails. This is where the three machines part: the same
driver, different heaps. X and Z stay close for longer: their tails are nearly the same (past 22 defects: 0.156 in
both, against 0.102 in Y) and, aligned sweep by sweep, their deep sweeps turn at the same defect 44% of the time
(X and Y: 8%). A halt needs one of these deep sweeps to walk into a wall from the left in the right state
(section 2).

What would decide a machine: a rule for the heap. The driver suggests treating the heap as a machine that is fed
three sweeps per 16 by an exactly known clock; if its response to a sweep could be described as a map on its own
list of blocks, the halting question becomes a question about that map, as for the F10 pair
(`holdouts/F10-doubling/`).

## 5. The halt chain of Y and Z (24 December 2026)

Y and Z move right with the same four transitions (A0, A1, B1, F0), so the following holds for both.

**Only one kind of wall matters.** A head moving left never crosses two 0s in a row (E on a 0 goes to F, and F on a 0
turns back), so a run of three 0s that lies right of the head is always met from the right first, and that meeting
shortens it. The walls of section 2 that are hit 113,000 (Y) and 169,000 (Z) times are of this kind: a rightward sweep
in state A makes them by erasing a run of 1s and the same sweep removes them on its way back. A halt needs a run of
three 0s made with the head on its *left*. Reading the tables, the only way to make one is F turning back on a 1 that
is followed by `0 0`.

**The chain.** That takes four visits of the rightward sweep to the same place, with the state on arrival
alternating (each step is a Lean theorem for every tape around it, `chain1_…` to `chain4_…` in each machine's
`lean/Rules.lean`):

| visit | arrives | sees | leaves | Lean |
|---|---|---|---|---|
| 1 | A | `0 0 1 0 0` (two `00` defects one pair apart) | `1 1 1 0 0`, turns back | `chain1_make_111_00` |
| 2 | F | the run of 1s | `0 1 1 0 0`, turns back | `chain2_F_turns_at_111` |
| 3 | A | `0 1 1 0 0` | `0 1 0 0 0`: a wall right of the head | `chain3_wall_left_of_head` |
| 4 | F | `0 1 0 0 0 1` | D on a 1: **halt** | `chain4_halt` |

If visit 2 or 3 arrives in the other state the pattern is erased, and if visit 4 arrives in A the wall is filled
with 1s (`chain4_safe`). Whether a visit arrives in A or F is the parity of the block before it (section 1).

**How far the runs get.** Plain simulation to 4·10^10 steps (`c/chain.c`, outputs `py/chain-4e10-Y.txt`,
`py/chain-4e10-Z.txt`) and an exact run-length simulation to 10^13 steps (`c/hunt.cpp`, 7 seconds a machine; its
events agree with the plain run step for step up to 4·10^10):

| to 10^13 steps | visit 1 (S1) | visit 2 in the turning state (S2) | visit 3 (S3: wall left of the head) | visit 4 in the turning state (halt) |
|---|---|---|---|---|
| X | 46 | 18 | 0 | 0 |
| Y | 25 | 8 | 2 (steps 237,808 and 12,617,745,441) | 0 |
| Z | 10 | 1 | 0 | 0 |

**X has the same chain** with B and A in the roles of A and F (B and A swap on every `01` crossed, B erases 1s, A
turns back on a 1) and D in the role of C: `B> 0 0 1 0 0` leaves `1 1 1 0 0`, and a halt is `B> 0 0 0 1`. The
five steps are Lean theorems for X too (`chain1_make_111_00`, `chain2_A_turns_at_111`, `chain3_wall_left_of_head`,
`chain4_halt`, `chain4_safe`).

The visit-1 events are spread over the whole run (Y: 2 to 3 per factor of 10 in the step count). Y has twice been
one arrival parity away from halting; both times the fourth visit came in the safe state. This is an observation,
not a proof in either direction: nothing here shows the arrival parities are free (X reaching visit 2 eighteen
times and visit 3 never suggests they are not, at least in X), and nothing shows a law that forbids the fourth
step. It does change what the question is: these machines may halt after a very long time. The four-step chain is
the only route: since the evening of 25 December this is a Lean theorem for all nine machines of section 7
(`lean/NineChain.lean`).

**Where the time goes at depth** (measured from checkpoints near 2·10^17 (Y), 4.6·10^16 (X) and 3.5·10^16 (Z)
steps, 4·10^8 simulator operations each). The driver (the first 20 to 30 pieces of the tape) takes about 1% (Z), 4% (Y)
and 0.5% (X) of the operations of `c/hunt.cpp`, so jumping its 64-sweep clock would gain almost nothing. Between 94%
and 97% go into the 0.02% to 0.1% of left-end visits that reach the far region. At the start of the run it is
different: at 10^13 steps the first 30 pieces take 64% (Y) and 36% (Z).

**The far region is orderly.** More than 99% of the tape's pieces (single cells and runs `(ab)^n`) lie in 57 (X), 80
(Y) and 95 (Z) stretches that repeat one short word, for example `(01)^10 10 11` in Z and `01 1 (01)^6 1` in Y. The
heap of section 4 is thus not a random list of blocks: most of it is a few dozen long periodic stretches. The head
eats such a stretch either in one crossing or one copy at a time while bouncing locally.

**Halt hunt.** `c/hunt2.cpp` keeps runs `(w)^n` of words up to 256 cells and crosses them with rules found by direct
simulation, including rules in which the head bounces back up to 256 cells. The tape shrinks from about 460,000 to
about 1,500 to 2,100 pieces, and the run is 2.5 (Y) to about 5 (X, Z) times faster than `c/hunt.cpp` at this depth.
Checked against `c/hunt.cpp`: same step, state, tape and events in 27 runs of 10^3 to 10^11 steps, and again cell by
cell over 6.7·10^14 to 3.8·10^15 steps at the current depth of each machine (`c/cmpstate.cpp`). Three longrun jobs
(`<machine>-halt-chain-hunt2` under `/mnt/project-files/jobs/`) run it towards 10^20 steps, logging S1, S2, S3, the
safe fourth visit (V4) and a halt. On 25 December 2026: no halt.

| | steps | S1 | S2 | S3 |
|---|---|---|---|---|
| X | 4.8·10^18 | 60 (the last at 6.2·10^16) | 18 (the last at 716,358,187,012) | 0 |
| Y | 7.1·10^18 | 38 | 9 | 3 (the third at step 895,574,799,011,560) |
| Z | 5.1·10^18 | 18 | 1 (at 12,547,727) | 0 |

The stages are getting rarer, at least in X: 18 of its 46 visits 1 up to 10^13 steps led to S2, and none of the 14 since. So
running on is unlikely to settle a machine: in 18 factors of 10 Y came to S3 three times, X and Z never. This is an
impression from a few events, not a law.

*Correction (25 December 2026).* Until then `c/hunt2.cpp` could leave a stage out of its log: for a run crossed
leftward it filled in the cells behind the head with copies of the run's word, though they are other cells. Halts and
step counts never depended on that check. It is fixed (such a stretch is now stepped cell by cell or tried with more
context), and the whole range from 4.9·10^16 (X), 2.3·10^17 (Y) and 3.7·10^16 (Z) steps was run again with the fixed
program: the same events, and the same state and tape at the end cell by cell (2.3 to 2.4·10^9 cells). Nothing had been
missed.

## 6. The driver of the first two blocks, proved for every tape beyond (24 December 2026)

Section 3 measured the driver. For its first two blocks it is now a Lean theorem in all three machines, checked by the
kernel: cut the tape a little way into the third block, with at least 11 pairs `10` there and **any** tape behind them;
then the left part is the same again every 16 sweeps for ever, the blocks 16 and 4 cells longer each time, or at some
arrival at the pairs the head never comes back over the last three of them (it halts further right, or stays there for
ever). It holds for the runs from blank tape, so a halt can only follow after the head is lost beyond the second block.
(`forever`, `run_from_blank`, `lost_of_haltsFromBlank` in each machine's `lean/Forever.lean` and `lean/FromBlank.lean`.)

| | blank-tape run on the cycle from step | arrivals at the third block in 16 sweeps, by state | claims | entries |
|---|---|---|---|---|
| X | 94,777 (sweep 128) | `BBCCCCCBCCCCCBCCBBBC` | 1,067 | 650 |
| Y | 354,197 (sweep 160) | `AABAABBBABBAAAAABAAA` | 1,073 | 727 |
| Z | 175,739 (sweep 128) | `AABBBABBAAAAABAAAAAB` | 1,000 | 696 |

The proof has three parts, the same as for [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](../1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md):

1. `cycle16` (`lean/Cycle16.lean`, `lean/Cycle16Glue.lean`, written by `py/cycle16.py`): the 16 sweeps for all lengths of
   the two blocks, in 36 pieces. The head goes over to the pairs 20 times, in the states listed (at a fixed cell). If each
   time it comes back as the leftward sweep, 6 more pairs stand there at the end.
2. A table of claims (`lean/ReturnData.lean`, written by `py/returns.py`): every way the head can come back from a tape of
   which only the first cells are known. The table supports itself, so it is right for every tape (`sound`,
   `lean/Return.lean`). Three pairs left of the arrival point the head always comes back as the leftward sweep, or not at
   all; an arrival uses up at most 2 pairs.
3. A second table (the entries) shows that these losses never add up to more than 8 pairs, since the cycle adds 6.

Nothing of this is about the irregular end. It says that the end sees nothing of the rest of the machine but the state of
the head at each arrival.

## 7. One core in nine machines (25 December 2026)

The trio is one machine, and six more holdouts contain it. Call X's states B, C, A, F `b, c, a, f`. Then the seven
transitions

| | reads 0 | reads 1 |
|---|---|---|
| `b` | 1 R `c` | 0 R `b` |
| `c` | (below) | 0 R `a` |
| `a` | 1 R `b` | 0 L `f` |
| `f` | 1 L `a` | 1 L `f` |

are in the tables of the nine holdouts below, up to the names of the states and left/right. (In Y, `a` on a 1 goes to C,
which does the same as `f` with a detour of two steps.) When `c` reads a 0, all nine turn `0 1` into `1 1` and go back
left in `f`, and **all nine halt on `0 0 1`**. They differ only on `0 0 0`.

| machine | `b c a f` | on `c> 0 0 0` the head |
|---|---|---|
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` (X) | B C A F | leaves right in `f`, wrote 011 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` (mirror image) | C D B A | leaves right in `f`, wrote 011 |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` (Z) | A B F E | leaves right in `f`, wrote 111 |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | E F D C | leaves right in `f`, wrote 111 |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | E F C D | leaves left in `f`, wrote 101 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | F A D E | leaves left in `f`, wrote 101 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` (mirror image) | D E C B | leaves left in `a`, wrote 111 |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | B C A F | leaves left in `a`, wrote 111 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` (Y) | A B F E | leaves left in C (as `f`), wrote 010 |

(`py/core_search.py` finds the nine among all 602 folders.) Some of these links were known: Z and
`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` halt together ([`../ray-pair/`](../ray-pair/README.md)), and the two with 101
have the same table.

**In Lean, kernel only** (`lean/Core.lean`, `lean/Nine.lean`, `lean/check.sh`): each of the nine follows the core move by
move from any tape (`follow`), it halts if the core comes to `c> 0 0 1` (`halts_of_hits`), and as long as the core does
not come to `c> 0 0 0` it halts only then (`halts_iff`). So any two of the nine, started on one tape, halt together or not
at all unless the core first comes to `c> 0 0 0` (`halt_together`). From blank tape that does happen, at the far end of
the tape, where only 0s follow: this is where the nine runs part. In between, the irregular ends of section 4 obey
one rule; what differs is the list of defects that each machine's far end has put there.

**What the core does.** A sweep right flips every cell. The sweep back in `f` shifts the tape left by one cell, turning
round at every `00`. Alternating ground is unchanged by the two together (`ground_right`, `ground_left`), so everything
is in the doubled cells. The states `b c a b` repeat every 4 cells, so a sweep meets a doubled cell in one of two phases
(`lean/Particle.lean`, for any length of ground):

| doubled cell | one phase | the other phase |
|---|---|---|
| `11` | passed (`pass11`); the sweep back turns round on it, so that two sweeps go on to the right for one | turned back; becomes a `00` one cell to the right (`turn`) |
| `00` | passed (`pass00`); becomes `11` one cell to the left | turned back; becomes `1111`, three doubled cells (`burst`) |

**One doubled cell never halts, whatever sweeps arrive.** Feed one doubled cell on clean ground with sweeps in any order
of phases: it has just three shapes, `11`, `00` and `1111`, and the table of what each does with each phase closes
(`py/particle.py`; an exact finite computation, not yet one Lean theorem). It is the same for X, Y and Z, which explains
why they share the driver of section 3. So a halt needs two of these particles to meet.

**Two of them can halt.** For two doubled cells up to 14 cells apart, a search through every order of phases finds a halt
for each distance except two touching `11`, which vanish (`c/pairs.cpp`). The halting chain of section 5 needs four
sweeps in a row that alternate between the two phases (3 changes). One particle can send that out: if at most 2 changes
in a row come in, at most 3 go out, and if 3 come in there is no bound. So distances
and local patterns alone cannot exclude a halt. What is missing is a law for the order of phases that arrives.

**All nine reach the same stages** (`c/hunt2.cpp` now runs all nine; its tapes equal those of a plain run cell by cell at
10^6, 1.2·10^8 and 2·10^9 steps for each machine). To 2·10^10 steps the nine together come to stage 1 of the halt chain 138
times, to stage 2 47 times and to stage 3 nine times (six of the nine machines), without a halt. X itself has
never been at stage 3, but `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` has, and it has the same table with another start.
So no law of the table forbids stage 3.

**The stages die out with depth.** Eight of the nine were run on (`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` halts together
with Z), four of them for the first time this way (longrun jobs `<machine>-halt-chain-hunt2`, stopped at the steps below on
25 December 2026). No halt.

| machine | steps | stage 1 | stage 2 | stage 3 (at step) |
|---|---|---|---|---|
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | 1.5·10^15 | 76 | 14 (last at 6.7·10^11) | 3 (13,330, 95,614, 33,700,501,053) |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | 1.2·10^17 | 77 | 15 (last at 1.9·10^14) | 2 (40,324, 2,414,132,409) |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | 5.1·10^18 | 18 | 1 (last at 1.2·10^7) | 0 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | 1.3·10^17 | 95 | 22 (last at 2.1·10^14) | 1 (102,826,936) |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | 4.8·10^18 | 60 | 18 (last at 7.1·10^11) | 0 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | 2.5·10^16 | 9 | 3 (last at 3.7·10^15) | 1 (681,374,783) |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | 1.3·10^17 | 12 | 6 (last at 1.1·10^15) | 2 (57,806, 186,774) |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 7.1·10^18 | 38 | 9 (last at 8.9·10^14) | 3 (237,808, 12,617,745,441, 895,574,799,011,560) |

(The first machine's run is a ten-minute one without a longrun job. This program logs a few stages close to the end of the
tape that the count above leaves out.)

Summed over the eight:

| steps | stage 1 | stage 2 | stage 3 |
|---|---|---|---|
| 10^3 to 10^9 | 91 | 44 | 8 |
| 10^9 to 10^12 | 143 | 34 | 3 |
| beyond 10^12 | 151 | 10 | 1 |

Stage 2 follows stage 1 in 48%, 24% and 7% of the cases. Each of the 12 stage-3 events ended in the safe state. So a run of a few
more factors of 10 has little chance to halt (roughly 1% a machine), and if the stages keep getting rarer at this pace, the
chance that one of these machines ever halts is a few percent. That is an extrapolation from few events, not a
result; if the rate stops falling, each of them halts in the end.

**All stage-1 events lie at the far end of the tape.** In runs of a minute or less for each machine (at most 10^13 steps,
234 events, the last at step 5.2·10^12) every event after step 10^8 lies in the last 7% of the tape, and every one after 10^11
in the last 2%.

**What decides stage 2.** After stage 1 the tape has `1 1 1 0 0` there, and the next head to arrive either erases the 1s
(coming in `b`) or makes stage 2 (coming in `a`). In plain runs of all nine to 4·10^9 steps (`c/origins.c`; unlike
`c/chain.c` it also counts the patterns right at the end of the tape, where nothing but 0s follows):

| the tape is visited, before the next head arrives, | erased | stage 2 |
|---|---|---|
| only right of the place where the last head had turned | 440 | 0 |
| further left than that | 276 | 489 |

This is the retrace law of
[`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](../1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/README.md) (14 December), seen at
stage 1. **It is not a law of the table for every tape.** `c/return_rule.c` tries every word between the turning place and the
pattern: with no three equal cells in a row there is no exception up to 48 cells (about 1.4 million words), but with `111` in the
word the first exception has 36 cells (`010110101110101110101110101110100100`), and with `1111` 29 cells. Of all words of 32 cells
755 of 85,626 are exceptions. So a proof that a halt needs three trips past the last turning place would have to
control where runs of 1s can be, which is again a statement about the far end of the tape.

**The chain is the only way to halt** (Lean, kernel only: `lean/Chain.lean`, and `lean/NineChain.lean` for each of the nine
from blank tape). If one of the nine halts, its run comes to

| | configuration | leaves |
|---|---|---|
| S1 | `c> 0 1 0 0 R` | `1 1 1 0 0 R` |
| S2 | `a> 1 1 1 0 0 R` | `0 1 1 0 0 R` |
| S3 | `a> 1 0 0 R` | `0 0 0 R` |
| stop | `c> 0 0 R` | |

in this order, with **the same tape `R` behind all four**, and with a 1 somewhere in `R`. The reason is short. What stands to the
right of the head was left there by moves to the left, and only `a` turning on a 1 writes a 0 on such a move. So `0 0 0 R` right of
the head can only come from S3, `0 1 1 0 0 R` only from S2, and `1 1 1 0 0 R` only from S1. Each of these is one step of an
induction on patterns of at most five cells. The turn at the blank end (`c> 0 0 0 0 ...`), where the nine differ, leaves none of the
patterns with a 1 behind.

So the stage logs above miss no way to halt, and a stage 1 with only 0s behind it can be ignored. This does not
decide a machine: the theorem says what a halt needs, not that it never comes.

## 8. The stages on made-up tapes (27 December 2026)

Section 7 rests on eight runs. `tools/c/meetrun.cpp` (tape as a list of irregular spots and gaps, each meeting of the head with a spot run once and remembered)
is fast enough to repeat the count on many tapes: take the tape of the run at step 10^8 or 10^12, change every gap above 40 cells at random by an even number (to
between half and one and a half times its length), and go on. Eight of the nine machines, about equally many tapes each (`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` does
not work with this program). S1, S2, S3 are the three configurations of the chain, with a 1 somewhere in `R`.

| steps | tapes | S1 per tape | S2 per tape | S3 per tape | halts |
|---|---|---|---|---|---|
| 10^8 to 10^9 (just after the change) | 1,445 | 7.0 | 3.0 | 1.2 | 1 |
| 10^9 to 10^10 | 1,444 | 6.5 | 2.1 | 0.24 | 1 |
| 10^10 to 10^11 | 1,443 | 7.0 | 1.8 | 0.19 | 2 |
| 10^11 to 10^12 | 1,441 | 6.7 | 1.3 | 0.14 | 0 |
| 10^12 to 10^13 (just after the change) | 79 | 5.6 | 1.4 | 0.90 | 0 |
| 10^13 to 10^14 | 79 | 3.7 | 0.51 | 0.05 (4 events) | 0 |

* **These machines can halt from tapes close to their own.** Four of the 1,445 tapes do. Two of the halts, within 10^9 steps, were repeated on a plain
  simulator and come at the same step.
* **The stages do get rarer with size.** Leaving out the first tenfold after each change, S2 and S3 fall by about a third per tenfold of steps. S3 follows S2 in about one case
  in ten at every size, and one S3 in about 270 led to a halt.
* **The odds are lower than thought.** At this pace the S3 events still to come from 10^15 steps on add up to well under one per machine, so the chance that one of them ever halts is
  of the order of 1 in 1,000 or less (before: a few percent). This is an extrapolation of a trend over five tenfolds of steps, with only four S3 events in the last line, not a proof.

Checked: tape equal to a plain simulator after 10^9 steps for all eight, and the three counts equal to those of a plain simulator up to 10^10 steps for all eight.

```sh
g++ -O3 -march=native -std=c++17 -o meetrun tools/c/meetrun.cpp
./meetrun 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF stages AC 1e8 4 5 1 2 100     # A, C: the states a, c of the core
./meetrun 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF stages AC 0 5 0 1 2 100       # the run itself, to 10^10 steps
```

For the two machines marked "mirror image" in section 7, give the mirrored table (L and R exchanged).

## 9. The rules of a whole row of defects, in Lean (27 December 2026)

Section 7 has the rules for one doubled cell and one sweep. `lean/Defects.lean` (kernel only) has them for a whole row: alternating ground with defects in it, any
number of them, gaps of any length. As long as no two defects touch, four kinds are enough: `11`, `00`, `1111`, and `0000`, which only occurs behind a head going
right.

| the head comes | to `11` | to `00` | to `1111` | to `0000` |
|---|---|---|---|---|
| from the left, in `c` (on 1) or `b` (on 0) | turns back; `00` one cell further right (`turn_11`) | turns back; `1111` (`turn_00`) | turns back; `11` two cells further right (`turn_1111`) | does not occur |
| from the left, in `b` (on 1) or `a` (on 0) | passes; `00` (`pass_11`) | passes; `11` (`pass_00`) | passes; `0000` (`pass_1111`) | does not occur |
| from the right | passes; `11` one cell further left (`back_11`) | turns to the right; `11` one cell further left (`back_00`) | does not occur | turns to the right; `00` two cells further left (`back_0000`) |

* **No such move halts, and the kinds stay the same four** (`gas_moves`). So **a halt needs two touching defects, or an end of the row**: a machine with the core that halts
  from such a row first comes to one or the other (`halt_needs_touch`, for every table with `IsCore`, so for all nine).
* This does not decide the machines. Defects do touch in the runs, again and again, nearly always without harm; and at the end of the tape the nine tables differ.
  Section 5 says what a touching pair must do to halt: the chain of four visits.

**Long runs in Lean.** `lean/Ground.lean` keeps a tape as such a row, with runs of any length, so touching defects and the ends are covered too, and
runs any machine on it, crossing a gap of any length at once. It is proved to be the machine's own run, step count included (`move_sound`, `makes_sound`). With it Lean checks (`native_decide`)
that eight of the nine make 10^12 steps from blank tape without a halt, and `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` 10^8 (its way back to the left has a detour, which is not jumped). The checked
runs so far had 10^7 steps. `lean/Deep.lean`, `lean/check_deep.sh`, about 4 minutes. (Section 14 goes further.)

## 10. Which touching defects can halt (27 December 2026)

Section 9 stops where two defects touch. `py/touching.py` follows every touching pair through every order of heads. A head from the left comes in the turning phase (T) or
the passing phase (P); after a head has left to the right it comes back from the right. There are only 16 cases before the two part, become one harmless piece or vanish:

| on the ground | head from the left, T | from the left, P | from the right |
|---|---|---|---|
| `1111 00` | `11 00` | parted | |
| **`11 00`** | **`000`** | `11 0000` | `111` |
| **`000`** | **halt** | `11111` | vanishes |
| `00 11` | `11111` | parted | `11 00` |
| `00 1111` | `1111111` | parted | |
| `0000 11` | | | parted |
| `11 0000` | | | `11 00` |
| `111` | vanishes | `000` | `111` |
| `11111` | `111` | `00000` | |
| `1111111` | `11111` | `0000000` | |
| `00000`, `0000000` | | | two 0s fewer |

**One pair can halt, and only in one way.** A halt needs `000` right of the head, that comes only from `11 00` there, that only from `1111 00`, and that only from two `00` one cell
apart, `00 1 00`. So four heads in a row must come to this pair in the turning phase. One head in the passing phase at the second, third or fourth visit saves the machine. These are
the four visits of section 5; new is that every other touching pair is harmless, and why.

**In Lean, kernel only** (`lean/Touching.lean`, for all nine machines): the rules of these cases for every row around them and gaps of any length. From a row with at most two defects at
one place the core goes to such a row (`two_moves`). So a halt needs a head in the turning phase at `00 1 00` (`Twin`), or three defects at one place (`Crowd`), or an end of the
row (`Edge`): `halt_needs_twin`. `twin1` to `twin4` are the four visits, `twin2_pass` to `twin4_pass` the ways out.

**Three defects at one place** are not covered by the table. By section 7 the four visits are needed there as well, but other visits can come between them. On 30,000 random short tapes the core halted from 2,877
in which the four visits all came during the run; in 2,865 they were four heads in a row, in 12 something else came between.

## 11. Can the four heads come? Yes, from four ordinary defects next to the pair (27 December 2026)

By section 10 a halt needs four heads in a row in the turning phase at the pair `00 1 00`. Is there something in the row left of the pair that never lets this happen?

**No.** This row sends the four heads by itself. From the pair leftwards: `0000`, `00`, `00`, `0000`, with 3, 3, 3 and 5 cells of ground in front of them, or any multiple of 4 more
in each gap. The head never passes the last of the four, so it does not matter what stands further left, nor what stands behind the pair.

**In Lean, kernel only** (`lean/Local.lean`): `four_send_four` for gaps of any length and any rows on both sides; `nine_halt_from_senders`: each of the nine machines halts from there.
The shortest such word found has 36 cells (`010000101010010100101000010110010010`, the head on cell 28 in the state of `a`).

**Fewer than four defects need heads from outside** (`py/senders.py`, an exact search of all rows with gaps mod 4, for defects that stand far apart; a program, not Lean):

| defects left of the pair | rows | what must still come in from further left, at the least |
|---|---|---|
| 0 | 4 | 4 heads, the phase changing 3 times in a row |
| 1 | 24 | 5 heads, with a change of phase |
| 2 | 144 | 4 heads, with a change of phase |
| 3 | 864 | 2 heads, or 3 heads that are all in one phase |
| 4 | 5,184 | nothing, for 8 of the rows |

So no law about the order of the heads that come from the left end of the tape can exclude a halt, however regular that order is.

**The machines' own tapes send them too.** `c/plant.cpp` runs each of the nine to 10^8 steps, puts the pair at 4,000 random places in each part of its tape, clean ground behind it, and follows the
head from there:

| place | pairs that get all four heads, mean of the nine | machines in which that happens |
|---|---|---|
| left third | 0.04% | 5 |
| middle third | 3.6% | 2 (16% in each) |
| right third | 0.47% | 8 |
| last 5% (where the pairs arise) | 0.31% | 6 |

Each of the nine has such places, and each of these halts was repeated with the plain table. (For `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` 36% of the pairs in the last 5% stayed undecided: the head left the tape or took over 2·10^8 steps.) Pairs a few cells apart see the same defects, so the percentages rest on fewer places than pairs.

**What is left.** Nothing that stands on the tapes at 10^8 steps protects the machines; only where and when a pair arises does. A pair that arises by itself is safer than a planted one: a planted
pair in the last 5% that gets the first head goes on to a halt in about 1 case in 160, in section 8 it was about 1 in 10,000. Section 12 finds the reason:
the machines keep a rule that most of the halting plants break, and the row proved above breaks it too. All nine stay open, and the odds of section 8 stay as they are.

## 12. Where the pairs come from, and a rule that the machines' own rows keep (27 December 2026)

**Pairs do arise.** Eight of the nine runs (all but `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`, up to between 10^13 and 4·10^14 steps) make 608 of them (`tools/c/meetrun.cpp`, `stages … log`; `py/rule.py`):

| steps | pairs made | first head turned back there | second | third |
|---|---|---|---|---|
| 10^3 to 10^6 | 35 | 15 | 8 | 2 |
| 10^6 to 10^9 | 159 | 82 | 26 | 2 |
| 10^9 to 10^12 | 235 | 140 | 32 | 2 |
| 10^12 to 10^15 | 179 | 88 | 5 | 0 |

So the tape does not forbid the pair, and about half of the pairs get the first of the four heads.

**A pair is made in one way only** (Lean, kernel only, `lean/Made.lean`): a head turns back at a `11` that stands two cells left of a `00`: `c> 1 1 0 1 0 0 R`, then `a> 1 0 1 0 0 R`, which leaves
`0 0 1 0 0 R`. For each of the nine machines from blank tape (`…_made`): a halt comes after these two, S1, S2 and S3, in this order and with the same tape `R` behind all of them.

**The rule.** A `0000` stands only left of the head, and is made by a head that passes a `1111`. That head goes on in a fixed phase, and must pass the next defect too. So the ground to the right of a
`0000` is not free: it has 3 cells mod 4 up to a `00` or `0000`, and 2 mod 4 up to a `11` or up to a new pair. In Lean (`lean/Law.lean`, kernel only): the core keeps this rule for gaps of any
length as long as no defects touch (`law_moves`, `law_until_touch`).
In the 608 rows left of the pairs it holds for 3,181 of 3,185 `0000`.

**Rows that keep the rule hardly ever halt.** All rows of single defects far apart, gaps mod 4 (`c/rows.cpp`, exact, but a program):

| | shortest row from which the four heads come without help from outside |
|---|---|
| all rows | 4 defects |
| rows that keep the rule (touching defects: section 13) | 13 defects (5 rows of about 10^9; two of them checked on single cells) |

**This is why real pairs are safer than planted ones.** Of the 144,000 pairs of section 11 (`c/plant.cpp`, only the nearest defect tested):

| | pairs | halts |
|---|---|---|
| planted so that a nearest `0000` breaks the rule | 7,549 | 2,525 (33%) |
| the others | 136,451 | 42 (0.03%) |

**What breaks the rule in the runs** is touching defects. If a `000` stands three cells to the right of a `0000`, a head from the right makes it vanish, and the next defect that it passes stands at a wrong
distance. That needs a third defect at the place, and it left a trace in 4 of 3,185 cases.

**What is left.** A halt in one of the nine needs a broken rule near a new pair, or at least 13 defects in the right order, or the right heads from the left end of the tape. None of the three is excluded, so all nine stay open.
(Corrected in section 13: the made-up tapes of section 8 change gaps by even numbers, so about half of the changes break the rule. Tapes made with multiples of 4, which keep it, halt about as often.)

## 13. How touching defects get round the rule: the shape `0000 101 00000` (27 December 2026)

**What breaks the rule.** On random dense tapes with many touching defects (`py/broken.py`) every broken place has one of two causes: a `000` next to the `0000` vanished when a head turned at it, or the `0000` is
what is left of a run of six or more 0s. In plain runs of 5·10^9 steps no head ever turned at a run of six 0s, so only the first cause is left. It comes 15 to 59 times in each of eight machines (never in
`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`), and in all but 6 of 286 cases the `000` had been a `00000` there that lost two cells to an earlier head. The broken place lasts until the next
head gets there. The 4 cases of section 12 are such places that were still standing when a new pair was made.

**There is no simple stronger rule.** A search for a conserved sum over the defects (kind, side, colour, place mod 4 or 8, and the state of the head) finds nothing beyond trivial ones once touching defects are included.

**The dangerous shape.** Halts from tapes that keep the rule do exist, and about half of all halts found come one way. 4,146 made-up tapes were made as in section 8 but with gaps changed by multiples of 4, and followed from 10^8 to 10^11 steps:
11 halts. On 3,272 with even changes: 14. In 13 of these 25 the pair was made beside a `000` that stands right of a `0000`. The reason (Lean, kernel only, `lean/Danger.lean`):

* A head turns at the `00000` of `0000 101 00000` and leaves `000`. If it then makes a pair at the next `11`, **three of the four heads of a halt follow by themselves** (`three_of_four`), for gaps of any length and
  whatever stands further left and behind the pair. They turn at the `000`, which vanishes, at the `0000`, and at the `00` that this leaves.
* Then one more head in the turning phase is enough (`fourth_stops`).
* If the next defect to the left is a `00`, 1 cell mod 4 from the `0000`, this head comes too: **all nine machines halt from there** (`nine_halt_from_shape`), in the smallest case after 124 to 176 steps.
  This row keeps the rule of section 12, so that rule alone can never prove that a machine runs on forever.
* With 14 random defects that keep the rule further left, 53% of 4,000 such rows halt before the head leaves the row (`py/shape.py`).

**How often it comes.** On a third set of tapes (3,002, multiples of 4; from 10^8 to 10^11 steps):

| what stands next to the new pair | pairs | a first, second, third head turned | halts |
|---|---|---|---|
| `0000 101 000` | 6 | 6, 6, 6 | 3 |
| `000`, something else behind it | 12 | 11, 8, 6 | 0 |
| no `000` | 94,356 | 48,173, 11,924, 1,363 | 2 |

None of the 608 pairs of the real runs has a `000` next to it. At the rate of the table one would expect 0.1, so this says nothing against it. The way to a halt is thus known in every step, and it is short: what keeps the
machines running is that a pair is rarely made just after a head turned at a `00000`. Nothing found so far in the rules forbids it. All nine stay open.

## 14. No halt within 10^15 steps, in Lean (27 December 2026)

The proved rules of sections 9 and 10 make a faster program. `lean/Leaps.lean` runs the core from defect to defect: `hop` crosses the ground to the next defect in one move (`hop_sound`), `hit` applies the rule
that fits there (16 cases, `hit_sound`), and where none does (three defects at one place, or an end of the tape) `detour` goes cell by cell until the head stands on ground again. The program counts the
moves of the core, and a machine makes at least one step per move (`follow` in `lean/Core.lean`). So what it counts is a lower bound for the steps of the machine (`runs_of_play`). The end of the tape, where the
nine tables differ, is taken from `lean/NineChain.lean` (`lean/Edges.lean`). The detour in the table of `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`, which stopped the older program, costs nothing here.

Evaluated from blank tape with `native_decide` (`lean/Leapt1.lean` to `Leapt9.lean`, `lean/check_leapt.sh`, about 20 minutes on four processors):

| machine | does not halt within | before |
|---|---|---|
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | 10^14 steps | 10^12 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 10^15 steps | 10^8 |
| the other seven | 10^15 steps | 10^12 |

For most of the nine, ten times the steps cost about three times the work. `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` gathers far more defects (3,849 at 10^12 steps, 7,529 at 3·10^12), and its work grows nearly as fast as
the steps. The bounds rest on Lean's compiler besides the kernel; that the program is exact is proved by the kernel alone. The unproved runs of section 8 and of the machines' own folders go further, to between 10^15 and
10^18 steps.

## 15. The signal tidies itself (27 December 2026)

Play with it: [`pages/holdouts/halving-cascade/tidy-signal.html`](../../pages/holdouts/halving-cascade/tidy-signal.html).

A head comes to a cut of the tape from the left in one of two phases, `b` or `a` (states of the core), and in the end goes back over it. So a wall (a defect of section 9) learns nothing but a word in these
two letters, and it hands a word on to its right. Written this way the run is a chain of small automata, and one wall can read the letters of millions of sweeps at once.
`c/front.cpp` does this exactly, for all nine machines.

**What the walls do to the word (measured).** At the left end of the tape the word is irregular. Behind many walls it is close to the *tidy signal* `bbbaaabbbaaa…`. Read in threes, call a *slip* a three that
begins with two different letters. Slips in the last sixteenth of the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` (at 2^32: the last hundredth), by the number of walls passed:

| walls passed | sweep 2^20 | 2^24 | 2^28 | 2^32 |
|---|---|---|---|---|
| 20 | 2,016 | 33,664 | 431,104 | 2,698,538 |
| 60 | 323 | 3,849 | 56,267 | 379,914 |
| 100 | 71 | 667 | 10,136 | 69,214 |
| 200 | | 15 | 395 | 2,370 |
| 300 | | | 17 | 49 |
| all single walls (number) | 25 (125) | 21 (223) | 4 (319) | 1 (379) |

About every 19 walls the number halves, while the threes get through, in any order (section 16). The last line is what reaches the first place where several walls stand close together, and only there can a halt be made. It does not grow although the run gets
16 times longer from column to column. That would explain why the visits before a halt get rarer (section 8). It is a measurement on one machine up to sweep 4.1 billion, not a theorem, and the numbers in that line are small.

**A tidy signal cannot halt the machine (Lean, kernel).** `lean/Tidy.lean`: if every wall of a row stands in the right phase (`Row`; a finite check for each wall and its ground, `tile`), then one period `bbbaaa` moves the whole row,
of any number of walls at any distances, four cells to the left, unchanged, and the last wall hands on one period (`row_moves`). At the far end of the tape a fixed block is added in every period, so a row with its far end answers any
number of periods and the machine does not halt while they last (`tidy`). `lean/TidyNine.lean` (written by `py/tidy.py lean`) gives 16 such walls with their phases and a far end that fits for eight of the nine machines, for example
`H5380_tidy`. The ninth, `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`, takes a detour on its way back and is left out. What is missing for a proof that these machines never halt: that slips stop
reaching the far end, or do no harm there. A single slip is not harmless in general, it can move a wall relative to its neighbours.

**Threes in any order (complete search, C++).** `front two CLASS K LIMIT` starts from two walls of any of the three commonest kinds, K pairs of cells apart, and follows every word of a class. With words made of threes (`bbb` or `aaa`, in any order), K = 14 or 25, no halt is
reachable: 514 and 780 situations in all. The same holds with a free last letter in every three (260 and 204). With free letters a halt is reachable after 37 letters (K = 14) and 65 letters (K = 25). For rows of up to ten walls, 3 to 20 pairs
apart, 3,000 random words of threes gave no halt either; with gaps of 1 to 4 pairs 31 of 3,000 halted. So slips or walls that are already close are needed.

**Looking for a halt (C++, unproved).** `front run` with checkpoints; no halt so far:

| machine | sweeps | steps, about |
|---|---|---|
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | 2^34.4 | 2·10^21 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | 2^33.4 | 5·10^20 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | 2^34.3 | 1.6·10^21 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | 2^31.6 | 4·10^19 |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | 2^33.5 | not worked out |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 2^31.9 | not worked out |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | 2^31.7 | not worked out |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | 2^29.6 | not worked out |

The step counts come from 3.6 steps per sweep squared, measured at sweep 20,000. The runs were stopped here on 27 December 2026. Checks of the program: on all nine machines the tapes of 16 sweeps up to sweep 9,000 are those of a direct run, for
`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` those of 84 sweeps up to sweep 40,000; and at 10^15 steps the end of its tape is where the older simulator `raysim` has it.

## 16. A charge that no row of defects can remove (27 December 2026)

Can the measured part of section 15 be proved, that every wall tidies the signal further? Not in that form. `lean/Charge.lean` (kernel only) proves a law that forbids it.

**The law.** Give a letter `b` the charge 1 and a letter `a` the charge −1, a wall `11` the charge −1 and the walls `00` and `1111` the charge 1, and count modulo 3. A pair `01` of ground turns `b` into `a` and back, so every
charge gets a sign from the parity of what stands to its right. Then for **every row of such walls, of any length, and every word of letters**, the charge that comes out on the right is the charge that went in plus the change of the charge of
the walls (`charge`). `run_sound` says that the machine does what the law speaks about; the finite check of it (`…_walls`) is done for eight of the nine machines, not for the one of section 15 with the detour. The law holds as long as the walls
keep some ground between them. When two walls meet and vanish it breaks (`py/charge.py`, 20,000 random rows: it holds in all 545,578 states that still have all their walls, and fails in all 113,197 states where two are gone).

**What it means.** A period `bbbaaa` has charge 0. Take a tidy signal and leave out one `b`: the charge that is missing cannot vanish, so something irregular comes out behind every row of walls that ends up as it was
(`charge_comes_out`). Only a neutral place can be tidied away, for example a missing `ba`. Simulated on rows of random walls, one irregular place at a time, 120 walls (`c/oneslip.cpp`): 463 of 596 neutral places died out, of 2,404 charged ones none.
So single irregular places are not worn down by the walls. Their number can only fall when they come close to each other.

**What the slips of section 15 leave out.** `front slips` now also counts every gap between two tidy stretches of 12 or more letters. In the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` near sweep 2.9·10^8, 1/16 of the run:

| walls passed | slips | gaps between tidy stretches | of these charged |
|---|---|---|---|
| 100 | 10,490 | 6,803 | 3,181 |
| 200 | 383 | 503 | 115 |
| 260 | 96 | 168 | 64 |
| 300 | 26 | 224 | 131 |

The slips keep falling, but the gaps do not: far out nearly all of them are places where a whole three is missing (198 of 224 at wall 300), and these do not become rarer. (The columns count different things, so a slip need not be a gap.) So "the walls tidy the
signal" is true only for the rhythm of three, not for the order of the threes. A complete search found no halt of two walls 14 or 25 pairs apart as long as that rhythm is kept (section 15).

**What a proof would still need.** (1) That slips stop reaching the place where several walls stand together, for all time; by the law above this needs a statement about how irregular places meet, not about one of them. (2) That threes in any
order do no harm there, for more than two walls. Both are open, and the numbers in section 15 do not decide (1).

## 17. No halt within 10^15 to 10^17 steps, in Lean (28 December 2026)

The program of section 15, with a proof. A head comes to a cut of the tape in state `b` or `a` and goes back over it in state `f`; so the tape right of the cut answers a word of letters, whatever stands left of it (`Seq` in
`lean/Letters.lean`). Three facts about such words carry everything:

* Four cells of ground `0101` hand every letter on unchanged, in 8 steps (`ans_ground`).
* What one piece of tape hands on is the word that the next piece reads (`mids_ok` in `lean/FarEnd.lean`), so the pieces are run one after the other, each through the whole word.
* What a group of walls does with eight letters depends only on the group, as long as it has 2 to 4 fours of ground at each side (`few` in `lean/Row.lean`). It is worked out once by running the machine, and remembered
  together with its proof. After that it costs one look at a table.

The tape is a left end, a row of groups with ground between them, and a far end that is stored as repeated words (`lean/Play.lean`). When groups come so close that the ground between them runs out they are joined, and a group with much ground
inside is cut. `play_ok` says: if `play` counts `N` steps, the machine makes `N` steps from blank tape without halting. It asks only for the six moves on ground (`OnGround`), so one proof serves all the tables.

One table does not fit at once: `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` turns at a wall into state C instead of E, and C makes a detour of two steps on a 0. `lean/Detour.lean` proves that the machine without the detour, with
`F1 -> 0LE`, makes no more steps (`of_short`, kernel only). So this machine is one with the core and an ordinary table, just slowed down.

Evaluated from blank tape with `native_decide` (`lean/Walls1.lean` to `Walls9.lean`, `lean/check_walls.sh`, 13 to 85 minutes each on one processor):

| machine | does not halt within | before |
|---|---|---|
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | 10^17 steps | 10^15 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | 10^17 steps | 10^15 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | 10^15 steps | 10^14 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 3·10^15 steps | 10^15 |
| the other five | 10^16 steps | 10^15 |

The time depends on how often groups of walls come close to each other, and differs much from machine to machine. The bounds rest on Lean's compiler besides the kernel; that the program is exact is proved by the kernel alone.
The unproved runs of section 15 go further.

## Files

* `lean/Letters.lean`, `lean/FarEnd.lean`, `lean/Row.lean`, `lean/Play.lean`, `lean/WallNine.lean`, `lean/Detour.lean`, `lean/Walls1.lean` to `Walls9.lean`, `lean/check_walls.sh`, `py/walls.py`: section 17.
* `lean/Charge.lean`, `py/charge.py`, `c/oneslip.cpp`, `c/front.cpp` (`slips`): section 16.
* `c/front.cpp`, `lean/Tidy.lean`, `lean/TidyNine.lean`, `py/tidy.py`, `pages/holdouts/halving-cascade/tidy-signal.html`: section 15.
* `lean/Leaps.lean`, `lean/Edges.lean`, `lean/Leapt1.lean` to `Leapt9.lean`, `lean/check_leapt.sh`, `py/leaps.py`: section 14.
* `lean/Danger.lean`, `py/shape.py`, `py/broken.py`: section 13.
* `lean/Made.lean`, `lean/Law.lean`, `py/rule.py`, `c/rows.cpp`: section 12.
* `lean/Local.lean`, `py/senders.py`, `c/plant.cpp`, `c/nine.txt`: section 11.
* `lean/Touching.lean`, `py/touching.py`: section 10.
* `lean/Defects.lean`, `lean/Ground.lean`, `lean/Rhythms.lean`, `lean/Deep.lean`, `py/deep.py`, `lean/check_deep.sh`: section 9.
* `c/cascade.c`: plain simulator with three outputs (defect lists per sweep, depth per sweep, wall entries).
* `c/chain.c`: logs the stages S1, S2, S3 of the halt chain (section 5); `py/chain-4e10-Y.txt`, `py/chain-4e10-Z.txt`
  are its outputs to 4·10^10 steps (about 7 minutes each).
* `c/hunt.cpp`, `c/verify.py`: the exact run-length simulator of the halt hunt (two stacks of cells and runs
  `(ab)^n`; a run is crossed in one go only by a rule checked by direct simulation; 128-bit step count) and its
  checkpoint check. `LR_CKPT=dir ./hunt MACHINE 13` runs to 10^13 steps and writes `dir/events.txt`.
* `c/origins.c`, `c/return_rule.c`: how the next head arrives after stage 1, in a run and on every word (section 7).
* `c/hunt2.cpp`, `c/verify2.py`, `c/cmpstate.cpp`: the faster simulator with runs of long words (all nine machines), its checkpoint check,
  and the cell-by-cell comparison of two saved states of either simulator.
* `py/cascade.py`: runs it for the three machines and prints and saves the checks above
  (`python3 holdouts/halving-cascade/py/cascade.py 1e10` takes about 15 minutes; `py/cascade-1e10.json` is its output).
* `py/core_search.py`, `py/particle.py` (`--diff`: the smallest patterns the trio answers differently), `c/pairs.cpp`,
  `lean/`: section 7. `py/nine.py` writes `lean/Nine.lean`, `py/nine_chain.py` writes
  `lean/NineChain.lean`.
* Lean: `holdouts/<machine>/lean/Rules.lean` (regenerate with each folder's `py/rules.py`, check with `lean/check.sh`).

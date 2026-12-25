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
the only route found; that there is no other way to put a wall left of the head rests on reading the tables, not
on Lean.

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

## Files

* `c/cascade.c`: plain simulator with three outputs (defect lists per sweep, depth per sweep, wall entries).
* `c/chain.c`: logs the stages S1, S2, S3 of the halt chain (section 5); `py/chain-4e10-Y.txt`, `py/chain-4e10-Z.txt`
  are its outputs to 4·10^10 steps (about 7 minutes each).
* `c/hunt.cpp`, `c/verify.py`: the exact run-length simulator of the halt hunt (two stacks of cells and runs
  `(ab)^n`; a run is crossed in one go only by a rule checked by direct simulation; 128-bit step count) and its
  checkpoint check. `LR_CKPT=dir ./hunt MACHINE 13` runs to 10^13 steps and writes `dir/events.txt`.
* `c/hunt2.cpp`, `c/verify2.py`, `c/cmpstate.cpp`: the faster simulator with runs of long words, its checkpoint check,
  and the cell-by-cell comparison of two saved states of either simulator.
* `py/cascade.py`: runs it for the three machines and prints and saves the checks above
  (`python3 holdouts/halving-cascade/py/cascade.py 1e10` takes about 15 minutes; `py/cascade-1e10.json` is its output).
* `py/core_search.py`, `py/particle.py` (`--diff`: the smallest patterns the trio answers differently), `c/pairs.cpp`,
  `lean/`: section 7. `py/nine.py` writes `lean/Nine.lean`.
* Lean: `holdouts/<machine>/lean/Rules.lean` (regenerate with each folder's `py/rules.py`, check with `lean/check.sh`).

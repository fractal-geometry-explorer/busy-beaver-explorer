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
so the three machines are not one run in disguise and a decode of one does not transfer. The halting question lives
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

## 3. The driver (measured exactly on runs; not proved)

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

## Files

* `c/cascade.c`: plain simulator with three outputs (defect lists per sweep, depth per sweep, wall entries).
* `py/cascade.py`: runs it for the three machines and prints and saves the checks above
  (`python3 holdouts/halving-cascade/py/cascade.py 1e10` takes about 15 minutes; `py/cascade-1e10.json` is its output).
* Lean: `holdouts/<machine>/lean/Rules.lean` (regenerate with each folder's `py/rules.py`, check with `lean/check.sh`).

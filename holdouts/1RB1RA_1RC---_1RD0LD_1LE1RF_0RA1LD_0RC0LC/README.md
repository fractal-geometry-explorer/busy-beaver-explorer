# 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC

bbchallenge id 41852. Open. A **queue of growing blocks**, tag-system-like: the tape is a row of blocks `1^n` separated by `0 0 1 0 0`; at
each visit of the left end the first block is taken apart, the second becomes the first with 8 more ones, every
other block gains 6 ones, and new small blocks are made at the right end. Checked 69,068 times in 3e9 steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1RC | --- |
| C | 1RD | 0LD |
| D | 1LE | 1RF |
| E | 0RA | 1LD |
| F | 0RC | 0LC |

## The exact map (25 December 2026)

Look at the tape as k ones, then the head in state D on the first cell of a finite word R, then blank. From blank tape
this shape is reached at step 3 with k = 3 and R empty. The next such tape depends on k and R only.

**One trip** (k at least 2). Read R from the left and pass every `11` and every `100`. At the first place where neither
fits, `0` becomes `111` and `101` becomes `10010`. The words it passed are the same again after the way back.
k goes down by 2. (Past its right end R reads as 0s.)

**The visit of the left end** (k is 0 or 1). With k = 1 the head makes one more trip; with k = 0 it only changes the
first cells of R (six cases, `last` in `lean/TripMap.lean`). Then it reads the first run of 1s, of length n:

| after the run of n ones | what happens |
|---|---|
| `000` | k becomes n + 3, R is the rest |
| `001` | k becomes n + 1, R is `10` and the rest |
| `01` | **the machine halts** |

**Lean** (kernel, `lean/TripMap.lean`): every move, for all k and all words R, and

- `halts_iff`: the machine halts from blank tape if and only if this map stops, started from k = 3 and the empty word;
- `next_none_iff`: the map stops only at a visit where the first run of 1s is followed by exactly one 0;
- `some_tape_halts`: from k = 2 and R = `00001` the machine halts, after 31 moves of the map.

`py/trip_map.py` has the same map with step counts. It agrees with the plain machine, tape and step, on 29,270 random
moves, 823 halts and the first 12,214 moves from blank tape. Of the 768 small starts (k up to 5, R up to 7 cells) 317
halt and 451 grow past 150 cells.

**Where the new blocks come from.** The queue law below is the effect of many trips. A trip that does not find an odd
block followed by two 0s stops there and adds 3 ones, so a block gains 3 when the changed place enters it and 3 when it
leaves: 6 in all. The front block of n ones pays for (n + 1)/2 trips; the trips left over when the changed place gets
past the last clean block write the new blocks at the right end. The details, the weights of the blocks and the measured
square-root law are in section C4 of [`F10-clusters/decode/README.md`](../F10-clusters/decode/README.md). The run-length
form of the map (`F10-clusters/decode/c4/qsim2.cpp`) ran 4,194,304 visits, 3.38·10^17 steps, without a halt; the front
block then has 12,197 ones, and in the normal queue a halt needs a front block of a single 1.

## A visit in a few operations, and 10²² steps (27 December 2026)

`lean/QueueRun.lean` (kernel): three trips get the changed place past one clean block `1^b 00 1 00` (b odd), which gains 6 ones (`sweep`, for every row
of clean blocks and everything behind them). So the queue law is a theorem for the clean part, and a program can keep the clean blocks in a queue
that is raised by 6 as a whole. At a visit with front block n there are (n + 1)/2 + 1 trips; three for each clean block, and the rest (between about -45
and 39 more than that, in the first 120,000 visits) work on the irregular end, which is at most 43 pairs long there. The program does about a million visits a
second. Its step count is a lower bound (8 steps for each word a trip passes), 0.2% below the real count at 3.4·10¹⁷ steps.

`lean/LongBound.lean`: `no_halt_far`, no halt in the first 10²² steps (`native_decide`, about 2.6·10⁸ visits, 6 minutes; `lean/check_long.sh`).

## The tape as words

At each visit of the left end: `1^n1 00100 1^n2 00100 ... 1^nk` + a tail where new blocks are built, e.g. step
2,999,129,327 (51 blocks): `297 303 287 275 281 259 261 247 255 245 ... 49 49 49 33 31 15 13 13 3`, tail
`1^3 (001)^4 1^8 (001)^4 1^5 (00111)^4`.

## The queue law

| block | at the next visit |
|---|---|
| n1 | removed |
| n2 | first, n2 + 8 |
| ni, i >= 3 | ni + 6, one place forward |
| tail | 0-2 new small blocks |

Checked at every visit of the first 3e9 steps (`py/queue.py`: 69,068 checks, no exception). A block made with a few
ones leaves the queue with about 6 x (queue length) ones: queue length 16 (8e6 steps), 25 (1.4e8), 38 (8e8),
51 (2.9e9), first block 103, 169, 227, 289. Runs like `43 43 43` travel through unchanged: the queue remembers what was
appended, as a tag system does. The tape grows by about one cell per visit.

## Sweeps (Lean, kernel, `lean/Rules.lean`)

* `a_right`: `L A>1^n R` -> `L 1^n A> R` (n steps).
* `d_zig`: `L 1 D>(11)^n R` -> `L (10)^n 1 D> R` (6n steps): the zigzag that takes a block apart.

## Halting

The only halting transition is B on a 1; B is entered only from A on a 0 (A writes 1, moves right).

## Status

Open. Kernel: halting configurations, 10,000 steps, the two sweep rules, and the exact map with `halts_iff`. Native: 10^22
steps. Trusted: no halt in 3.38·10^17 steps (run-length model); the queue law at every visit of the first 3e9 steps.

## For later

* By `halts_iff` a proof has to show that at no visit the first run of 1s is followed by a single 0. In the normal
  queue this means that the front block is never a single 1. What is missing is a lower bound for the size of new
  blocks against the length of the queue. The shape of the tape alone is not enough (section C4 of the F10 notes: random
  trip counts can halt), so the bound has to use the sizes.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.394; right: sqrt,
exponent 0.377). After 1,000,000,000 steps: 4,947 cells visited (1,276 left of the
start, 2,602 right), 4,149 ones.

- left, step 969,066,653: `E>0 1^225 0^2 1 0^2 1^219 0^2 1 0^2 1^217 0^2 1 0^2 1^231 0^2 1 0^2 1^209 0^2 1 0^2 1^199 0^2 1 0^2 1^195 0^2 1 0^2 1^185 0^2 1 0^2 1^191 0^2 1 0^2 1^169 0^2 1 0^2 1^171 0^2 1 0^2 1^167 0^2 1 0^2 1^157 0^2 1 0^2 1^153 0^2 1 0^2 1^145 0^2 1 0^2 1^147 0^2 1 0^2 1^127 0^2 1 0^2 1^135 0^2 1 0^2 1^127 0^`
- left, step 985,472,974: `E>0 1^235 0^2 1 0^2 1^223 0^2 1 0^2 1^219 0^2 1 0^2 1^211 0^2 1 0^2 1^213 0^2 1 0^2 1^193 0^2 1 0^2 1^201 0^2 1 0^2 1^193 0^2 1 0^2 1^201 0^2 1 0^2 1^185 0^2 1 0^2 1^169 0^2 1 0^2 1^159 0^2 1 0^2 1^161 0^2 1 0^2 1^145 0^2 1 0^2 1^151 0^2 1 0^2 1^133 0^2 1 0^2 1^127 0^2 1 0^2 1^135 0^2 1 0^2 1^121 0^`
- right, step 974,913,172: `0 1^15 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0`
- right, step 991,445,563: `0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Pages

- [`pages/holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/explainer.html`](../../pages/holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/explainer.html)
- [`pages/holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/proof-status.html`](../../pages/holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/lean/check.sh
python3 holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/py/queue.py 1e9
python3 holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/py/trip_map.py random 3000      # the exact map against the plain machine
python3 holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/py/trip_map.py run 2e7
python3 holdouts/1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/py/trip_map.py small 7 5
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 2, runs from blank tape without a halt to 5.66·10^12 machine steps (exact; tape:
153,254 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(27,500,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC 2 1000000000000000 run.ck 300`.

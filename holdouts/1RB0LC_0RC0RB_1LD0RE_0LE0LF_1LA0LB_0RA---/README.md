# 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---

bbchallenge id 170624. One of the six-state holdouts whose halting from blank tape is open. Group G01.
**Family:** Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X). The shared analysis code is in [`holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/) (`py/`, `c/`).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 0RC | 0RB |
| C | 1LD | 0RE |
| D | 0LE | 0LF |
| E | 1LA | 0LB |
| F | 0RA | --- |

## What it does

This machine is written in **frame A**, the frame the analysis uses: states A to E do all the work, D1 = 0LF is the only way into F, F0 = 0RA is this machine's own transition, and F1 halts.



All 14 machines of the family share this five-state core (frame A: `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_?---`):

| machine | frame | F0 in frame A | D1 | frame-A start | F-events to 10^11 |
|---|---|---|---|---|---|
| **1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---** | A | 0RA | 0LF | A | 13 |
| [1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---/README.md) | A | 0RB | 0LF | A | 7 |
| [1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/README.md) | A | 0RE | 0LF | A | 8 |
| [1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/README.md) | A | 1LB | 0LF | A | 8 |
| [1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---/README.md) | A | 1LC | 0LF | A | 5 |
| [1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---/README.md) | A | 1RA | 0LF | A | 4 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md) | B | 0RA | 0LF | C | 13 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---/README.md) | B | 0RB | 0LF | C | 7 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---/README.md) | B | 0LC | 0LF | C | 5 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | B | 1RA | 0LF | C | 4 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---/README.md) | B | 1LC | 0LF | C | 5 |
| [1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | B | 1LB | 0LF | C | 8 |
| [1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | B | 1RA | 1LF | C | 8 |
| [1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA](../1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA/README.md) | X | 1LB | 1LF | F | 6 |

Related holdouts with the same core but a different D1 or F0 (another group): `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---`, `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`, `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`, `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`, `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---`, `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`.

### Blocks and rounds

In frame A, away from rare moments, the tape is a list of blocks `(10)^b` separated by single 1s. At an *event*
the head is in state A on a 0 right after moving left, and the tape is

    0^inf (1000)^q  tail  A> 0 (10)^b_j 1 (10)^b_(j+1) 1 ... (10)^b_k 1 0^inf

where the blocks left of the head are *spread* as `(1000)^q` and the tail is in one of five phases
`10, 1, 1001, 101, 11`. A *round* runs right over the plain blocks (B: six steps per `1010`, which becomes
`0100`) and back (E, A, C, D: four steps per `1000`). A round on blocks j..k contains five rounds on blocks
j+1..k, so the blocks form a nested counter in base 5. A round on the last m blocks advances the tail one phase and
changes the blocks by (u is about half a block value, the theorems state the exact offsets)

| m | change | steps | proved |
|---|---|---|---|
| 1 | (+2) | 10u+59 (+53 from phase 1) | Lean kernel (`round_m1_p*`) |
| 2 | (-4, +12) | 10u0+50u1+485 (+469 from phase 1) | Lean kernel (`round_m2_p*`) |
| 3 | (-4, -18, +60) | 10u0+50u1+250u2+8455 (+8439 from phase 1) | Lean kernel (`go_spec`, `go_closed`) |
| m | (-4, -18, -90, ..., -18·5^(m-3), +12·5^(m-2)) | about sum 5^i b_i | Lean kernel, every m (`go_spec`, `go_closed`) |

(from phase 1 of the tail the first block gets 2 more). After five phases a `1000` of the spread block on the left is
used up: that is how the deeper block counts down.

Checking consecutive events of the run against this rule (`c/family.c events` + `py/check_rounds.py`): 30,679 events in 10^9 steps; transitions: same 14,749, same* 4,887, down 6,087, up1 3,934, up2 786, up3 155, up4 32, up5 5, X 43.
`same`/`same*` is one round, `upN` a round after which N more blocks are visible, `down` a block finished; the
exceptions `X` are the left end, the birth of a new last block, the merges after a block runs out, and F-events.

### Visits: the run as a map on block lists

A *visit* starts when the head, in state A after a move left, reads the 0 in front of plain blocks

    A> 0 (10)^b1 1 (10)^b2 1 ... (10)^bk 1 0^inf

and ends when the head first steps left of that cell. It never reads the tape on its left, so its result depends
only on the list l = [b1, ..., bk]: an exit state, a short prefix and a new list. In `lean/Family.lean` (generated
by `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_family_lean.py` from the template `py/family_generic.lean`; all frame A, then carried to this
machine by the conjugacy) the pieces are:

- seven tape rules proved by bbtools.symtm for all counts: PUSH `(2k+3)::(c+1)::R` spreads the first block
  (6k+15 steps), TURN `[2k+1] -> [2k+2]` (10k+14), TAIL1..TAIL4 move the tail of the spread block one phase
  (first block +3, +1, +1, +1; 9, 15, 15, 15 steps), POP folds a spread block of phase 5 back into the plain block
  2q+2 (4q+9), BIRTH `[2k+4] -> [2k+2, 8]` (10k+188);
- `go n l`, `goT n l`, `clean n l`: the recursion `go (b::c::bs) = (b-5) :: go l4` with `l0 = (c+1)::bs`,
  `l1 = bump3 (go l0)`, `l2..l4 = bump1 (go ...)`, and `go [b] = [b+1]`; `clean` (decidable) asks every spread block
  to be odd and >= 7 and every second block nonempty;
- **`go_spec`** (induction on the depth n, every left context L):
  `steps (goT n l) (L, 0 enc l, A) = some (L, 1 0 enc (go n l), E)` for every clean l;
- **`go_closed`** / `visit_closed`: if b1 is odd >= 7, the later blocks even, the last >= 2 and block i >= 2 +
  18·5^(i-2) for the middle ones, the visit is clean and gives (b1-5, b2-18, b3-90, ..., bk + 12·5^(k-2)) (a single
  odd block: b1+1); the step count is sum 5^(i+1) b_i + K_k with K = 9, 265, 4245, 91645, ... (`py/cf.py`, checked
  against the recursion, trusted);
- `round1..round4` (a visit and then a tail phase: the round rule of the table above), `birth`, `fevent`,
  `fevent_reads_zero`; `halts_iff` and `visit` for this machine's own table.

Every other visit (a small or even first block, a block that runs out and merges, the left end) is not a closed rule
yet but is still a function of the list. `py/hybrid.py` runs the machine as this map: clean visits by the closed
form, every other visit by the exact run-length simulator, recursively (visits inside visits) and memoised. Against
the direct run (`data/trajectory.json`, 100,000,033,912 steps) it reproduces all 21
left-end events and all 13 F-events exactly.
It then runs to **6.8·10^100 steps** in 19 s (`data/hybrid.json`): 248 left-end
events, 138 F-events, no halt (and to 1.0·10^200 steps in two minutes: 505 left-end events, 278 F-events, no halt; `data/hybrid_1e200.txt`).
The list grows to about 40 blocks, block i of size about 5^i; most visits are clean.

### The left end

Each return of the head to the left end of the tape starts a round on the whole list and adds 3 cells on the left.
The block lists at these moments (from `data/trajectory.json`, 100,000,033,912 steps):

| step | cells left of start | blocks |
|---|---|---|
| 9 | 3 | `[2]` |
| 133 | 7 | `[3, 6]` |
| 205 | 11 | `[13]` |
| 284 | 14 | `[16]` |
| 537 | 17 | `[16, 8]` |
| 4,658 | 20 | `[12, 16, 44]` |
| 221,839 | 23 | `[8, 114, 368, 104]` |
| 1,900,180 | 26 | `[8, 96, 1436]` |
| 2,171,249 | 29 | `[8, 78, 1346, 296]` |
| 3,912,046 | 32 | `[8, 60, 1252, 832, 524]` |
| 13,590,551 | 35 | `[8, 42, 1162, 382, 2976]` |
| 65,577,974 | 38 | `[8, 24, 1076, 1004, 6002, 1136]` |
| 199,012,387 | 41 | `[8, 6, 986, 554, 3752, 10608]` |
| 729,415,104 | 44 | `[6, 936, 302, 2492, 4308, 20996]` |
| 2,446,009,877 | 47 | `[6, 918, 212, 2042, 2058, 9746, 37496]` |
| 21,924,895,892 | 50 | `[6, 900, 122, 1592, 131850, 746, 3468]` |
| 23,860,269,309 | 53 | `[6, 882, 32, 1142, 129604, 1300, 35024]` |
| 47,706,629,202 | 56 | `[6, 860, 916, 128456, 24066, 5716, 128228, 11036]` |
| 69,829,907,223 | 59 | `[6, 842, 826, 128006, 121462, 128472]` |
| 73,670,430,146 | 62 | `[6, 824, 736, 127556, 119212, 117222, 37496]` |
| 96,532,141,637 | 65 | `[6, 806, 646, 127106, 116962, 105972, 137568]` |

Between left-end events b2 drops by 18, b3 by 90, b4 by about 450 (the closed form seen from the top: the
first block at the left end is even, so the top-level visit itself is unclean and simulated), while the last block
is born or grows; when a block runs out the list shortens and the neighbours merge. Values such as 296, 524, 1136, 37496 recur across the family: they are
fixed outcomes of a block being born.

### The halting condition

F is entered only by D1 = 0LF (frame A). F1 halts; F0 = 0RA (frame A) continues. In 100,000,033,912 steps there are
13 F-events, at steps 39,734, 84,610, 7,423,096, 61,170,138, 83,341,005, 19,760,364,771, 21,874,267,082, 21,875,438,978, 22,098,400,069, 22,104,444,157, 24,683,407,727, 49,599,980,477, 92,401,008,442; in the 6.8·10^100 steps of the exact map there are 138,
all reading 0, with surroundings `010001000100[F]001010101010` (97x); `010001000100[F]001010110101` (41x).

Every one of them is the same mechanism: an unclean visit exits in state C (prefix `0`) onto the 0 of a phase-1 tail
`10`; C0 = 1LD writes 1 and moves onto the tail's 1, D1 enters F one cell further left, and F reads the last cell of a
`1000` (or of the `100` in front of the spread block). `fevent` and `fevent_reads_zero` prove that this cell is 0
for every q and every tape around, so this kind of F-event can never halt. A halt needs another kind: a visit that
exits into F itself, or a C exit onto a different tail. Started from random block lists the machine does halt (about
one F-entry in 150; `[15, 31, 17, 59, 31]` halts after 63,153 steps, `py/random_lists.py`), so whether the blank-tape
run stays clean is a real question.

### Merges, the left end and the two rare events (third pass)

**The rules without cleanliness.** `go_spec` needs a whole visit to be clean. `lean/Visits.lean` (written by
`py/gen_visits_lean.py`) states the rules for visits whose nested visits only *end* the way clean ones do
(`Visit l X t`: back on the start cell in E with `1 0 enc X` on the right, the left untouched), whatever happens
inside them:

- `spread_gen`: a visit to `[2j+7, c+1, ...]` is PUSH, five visits, POP, with the bumps +1, +3, +1, +1, +1;
- `carry`: a visit to `[1, c, ...]` makes one visit to `[c+1, ...]` and exits in A one cell further left with `[1] ++ X`;
- `merge3`: a visit to `[3, c, ...]` (a block used up) makes one visit to `[c+1, ...]` and exits in C, the next
  block 3 longer: the merge;
- `sweep` (built with `run_gap` and `run_end`): a visit to even blocks `[2h_1, ..., 2h_k]`. The head crosses
  everything in B (`(10)^(2h) 1` becomes `(0010)^h 0`), turns on blank tape and starts a new block with a visit to
  `[1]`; then, from the last block to the first, one visit to `[t-1] ++ S` and three CARRYs each, and it leaves with
  the first block two shorter;
- `left_end`: at the true left end, 5 more steps give the first block its two back. So one left-end event leads to
  the next exactly as the sweep says, one cell further left.

All of them are proved for every list and every left context from short tape pieces proved by bbtools.symtm, and use
no axioms beyond `propext` and `Quot.sound`. None uses state F, so they hold for the core shared by all 40 machines.
What is still only simulated: visits to `[5, ...]` and `[0, ...]`, and what a parent does when a nested visit exits
in C (the merge spreading upwards).

**A merge-level accelerator.** `py/fast.py` runs the machine as these rules on lists, with no tape: SPREAD, CARRY
and SWEEP as above, clean visits by the closed form, and only the remaining visits (about 1 in 40) on the run-length
simulator of `hybrid.py`. A rule that meets an unexpected exit half way is undone and the visit simulated, so the
result is the same function as `hybrid.py`'s: on all 37 list machines of the family the left-end events (step and
list) and the F-events (step and cell read) agree with `hybrid.py` to 10^100 steps (`python3 py/fast.py check M N`).
It runs 10^200 steps in 6 s instead of 2 minutes.

**The two rare events.** Between merges, a round keeps two numbers of each pair of neighbouring blocks (`visit_conserves`):
the residue t_j mod 18 and the drift d_j = t_(j+1) - 5 t_j. `py/f05_danger.py` takes a real left-end list, puts
every pair of even values (a, b) at two neighbouring positions and runs the machine exactly for 12 more left-end
events. The pairs that halt are exactly those with (a mod 18, b - 5a) in a small set; for this machine
{(6, -4), (10, -6), (14, -8), (0, -10), (0, -2), (0, 0)}, the same at positions 1 (event 60) and 2 (event 20); for
`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` the same set and (16, -4); for
`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` and `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` larger sets with drifts
from -24 to 8 (`data/f05_danger.json`, 4,000 runs each). So a halt needs a block to run out while its drift is within a
few tens of 0: the next block then runs out within about one round of it. `py/f05_timing.py` watches every drift that is new at a left-end event (merges and
births make them; otherwise they are conserved) on a long run.

On this machine, `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` and `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` to
10^1000 steps (about 45 minutes each), and on the 37 list machines of the family to 10^300 steps (`data/f05_timing.json`):
no halt, no F-event reading 1, and no new pair in a danger set. After the 30th left-end event the smallest new |d| is
2,031,272 here (10^1000 steps, 6,494 new drifts), 26,382 over the three long runs, and 1,048 over all 37 machines
(`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---`, block 0 at event 35); only 6 of 72,361 new drifts are below 10^4.
Most new drifts at block j are of the size of the block, about 18·5^(j+1), but not all: in the run of
`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` a drift of -6,003,356,234 appears at block 495, where the blocks have
about 350 digits. So small drifts do come up deep in the list; none has come within the window. This is the shape of the open question, not an
answer: nothing proved keeps a drift out of the window. The three machines whose run needs the raw simulator
(`hybrid2.py`) are not in these runs; see "The three machines with a gadget" below.

### The three machines with a gadget (27 December 2026)

In the table with D1 = 1LF and F0 = 0LD (`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`,
`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`) an entry into F leaves `0 1` in place of
the `1` between two blocks for one visit. The exact map stopped near 10^22 steps for the first two and was never run for the third.
The cause was one missing shift rule: the head walked leftwards over `(0010)^n` one copy at a time, because the two cells it needs in
front of it were already folded into the run `(01)^m` on its right. `PeelRLE` in `py/hybrid2.py` unfolds one copy first. With it:

- **Runs.** All three pass 10^200 steps in about two minutes with no halt (`data/f05_run.json` in each folder); the entries into F agree with
  the plain simulator over the first 3·10^9 steps. `fast.py` and `fastdeep.py` handle the table too (`Fast2`, `Deep2`; lists and
  F-events equal to `hybrid2.py` to 10^100 steps and to `fast.py` to 700 left-end events). To 2,600 left-end events, 10^890 to 10^927 steps:
  no halt, 865 or 884 entries into F, all reading 0, 6,075 or 6,219 new drifts, none in the danger set, the smallest after event 30
  426,464 and 46,574 (`data/f05_deep_raw.json`).
- **Same halting window.** The scan of `f05_danger.py` gives the same six classes {(0, -10), (0, -2), (0, 0), (6, -4), (10, -6), (14, -8)}
  for this table at positions 1 and 2. One pair outside them, (32, 238) at event 20, halts within the 12 events as well, but by a
  second merge: three rounds later the list holds the neighbours 784, 3914, which is the class (10, -6).

### The first blocks of all forty machines (27 December 2026)

`front.py` (folder of `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`) now runs on all 40 machines; `py/front_family.py` collects the results
(`data/front_family.json`). Trusted computation, and a heuristic where chances are named.

- **No halt.** Each machine makes 2,500 left-end events on the exact map (about 10^848 to 10^1188 steps, estimated from the lists, 45,420 entries into F in all, every one
  reading 0). The first 150 blocks were then followed to left-end event 10^39.9 or later (149 blocks for
  `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---`, where the list cut at 150 blocks starts an event too large to simulate at the cut).
- **Odds.** Every new drift on the way is at least 684,386 in size, and a halt needs one within about 10 of 0. If a new drift is spread evenly over the size of the
  drifts it is made from, the chance of a halt after event 2,500 is below 4·10^-7 for each machine and below 2·10^-6 for all 40 together.
- **A first block of 1 changes the rates.** When block 1 runs out next to the first block b0, b0 changes by a few units or the two merge into a long
  first block. In the run of `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` it goes 10, 4, 1 by left-end event 317,573. With b0 = 1 block 1
  loses 4 a round instead of 18 and block i loses 18·5^(i-2), so the first drift is not conserved but grows by 2 a round. This lasts until
  block 1 runs out at event 41,291,116; the first block then vanishes, the next one (28,384,986,665) takes its place and the usual rates return.
- **The first block alone never halts a machine.** `py/firstblock_scan.py`: for each of the 16 tables, every b0 <= 40 with every next block
  below 20 and long blocks after it ends its event without a halt (1,640 events a table). So near the left end, too, a halt needs two blocks running out together.

### Deeper drift hunt (fourth pass, 4 December 2026)

**The window does not widen with depth.** `py/f05_danger_depth.py` repeats the halt scan of `f05_danger.py` deeper in
the list and over every residue: at list position 3 (a round lowers that block by 450) every even a < 450, at
position 7 (281,250 per round) every even a < 600, each with every even drift d = b - 5a in [-40, 40], run exactly
for 12 more left-end events from the list of event 60 (`data/f05_danger_depth_p3.json`, `data/f05_danger_depth_p7.json`;
21,425 runs). The halting pairs are exactly (a mod 18, d) in {(0, -10), (0, -2), (0, 0), (6, -4), (10, -6), (14, -8)}
for every a >= 2, the same six classes as at positions 1 and 2. So the window is absolute: a drift within 10 of 0,
whatever the depth, while new drifts at block j are spread over about 18·5^(j+1).

**A faster exact map.** In a left-end round the blocks are handled from the last to the first, each level one visit
and three CARRYs. When those four visits are clean the level is an exact affine map (the block loses 18, block i of
the rest loses 72·5^i, the last block gains 48·5^(n-1)), so a stretch of such levels sums in closed form.
`py/fastdeep.py` decides for each stretch exactly when every visit in it is clean (every middle block stays at least 2
after each visit, all even) and folds it in O(k); the other levels (merges, the tail, births) run through `fast.py`
unchanged. It reproduces the 10^1000-step run of `f05_timing.py` exactly (2,555 left-end events, 6,494 new drifts,
smallest 2,031,272 at event 31, smallest relative 0.00379 at event 2,134, 1,440 F-events) in 6 minutes instead of 45,
and agrees with `fast.py` list for list (`python3 fastdeep.py check 1200 nosteps`). It does not count steps;
`deepjob.py` reports log10(sum 5^(i+1) b_i), within 2 of the true number of digits.

**The run.** `py/deepjob.py` (a checkpointed job of the project's long-run tool) ran it to 7,953 left-end events, about
10^3127 steps, with 2,237 blocks at the end (`data/f05_deep.json`): no halt, 4,413 F-events all of the proved kind and
reading 0, 20,518 new drifts and none in the danger set. Among the 14,905 new drifts at conserved positions (neither block
the last one) the smallest relative size |d|/(18·5^(j+1)) is 1.4·10^-4 (event 2,795, block 781, |d| about 10^544),
apart from one case described below; no new drift after event 30 is below 2,031,272 in absolute value. Their relative sizes have a flat density near 0
(about 0.11 per unit: 12, 17, 17, 50, 81, 134, 160 per quarter decade from 10^-2 to 10^-0.5, a factor 10^0.25 per
step), as for uniformly spread values. The one exception is structured: at event 6,022 the
last two blocks (about 1,170 digits each) differed from the 5:1 ratio by only 4,255,656,916, and after the next birth
that pair became a conserved middle pair (relative size about 10^-1162) until a later merge removed it. So the tail,
where blocks are born with near-geometric values (296, 37496, 12·5^n - 4, ...), does make small drifts; this one was
still 4·10^8 times too large for the window, and no drift of any pair, tail pairs included, fell below 2,031,272 after
event 30. That tail mechanism, not the bulk, is where a small enough drift would most plausibly come from.

**What the run says about later merges.** Most blocks are frozen for a long time: at event 2,555 the first 24 blocks
have 4·10^4 to 6·10^8 rounds left before they run out (block 0 at about event 628,655, block 2 at 43,894), and their
drifts are fixed until then (the smallest |d| anywhere in that list is 11,397,318, block 0). All the activity is near
the tail and at rare merges. On the uniform model the chance that a new drift at block j lands in the window is about
6·0.11/(9·18·5^(j+1)); summed over the drifts of this run after event 30 it is about 0.005, almost all from the first
few hundred events, since almost every later new drift sits hundreds of blocks deep. So the run does not change the
assessment (Collatz-type, low odds). What is left as a source of a halt is (a) small drifts made at the tail by births,
as the one at event 6,022, and (b) the merges of the shallow, frozen blocks, the first of them around event 4·10^4,
far beyond any simulation (about 10^17000 steps). A next step for (a) is to study the birth values: which differences
from the 5:1 ratio the last two blocks can have when a birth freezes them.

### Is there one invariant for the F05 plan? (fifth pass, 6 December 2026)

The *F05 plan* asks for one invariant showing that every entry into F is the `1 0 0 0 D>1 1` context of `fevent`.
Since F1 is the only halt and `fevent_reads_zero` covers that context, such an invariant is exactly a proof that
the family never halts; it is not a smaller question. Two screens on this machine's exact run to 10^300 steps
(762 left-end events, `py/drift_origin.py`) say that it cannot be a congruence:

- **No residue is avoided.** The conserved drifts take every residue modulo 7, 8, 9, 11, 13, 16, 25, 27, 32, 64, 81,
  125 and 144 that their parity allows, and on the run to 10^150 the pairs (block mod 18, drift mod 18) of the middle blocks take 80 of
  the 81 classes, including all six classes of the halting window found by `f05_danger.py`.
- **Merges add drifts.** Of the new drifts that are neither a small correction of an old one (369) nor made at the
  tail (2,108, where the last block grows and is born), 203 are the sum of the two drifts around the block that ran
  out, up to a small offset (mostly +12, +14, -14, +2, +18). A merge joins a negative drift (the block runs out
  before its left neighbour) and a positive one (before its right neighbour), so the halting window, a drift within
  10 of 0, is a near-cancellation of two large numbers of opposite sign.

So the open question is a cancellation question of Collatz type, as the first four passes concluded; a proof along
the F05 plan would have to control the sizes of the drifts made at merges and births, not their residues.

### No size ordering at merges (sixth pass, 7 December 2026)

Since a halt at a merge is a near-cancellation d_l + d_r of the two drifts around the block that runs out, the one
non-residue route left was a size ordering: if one of the two were always much smaller than the other (say the newer
one), the sum could never come near 0. `py/merge_sizes.py` measures it on the 203 sum-type merges of the run to
10^300 steps, and on three more machines of the family to 10^200 (115, 132 and 119 merges for
`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`, `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` and
`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA`). There is no ordering:

- the signs are as expected (d_l < 0 < d_r in 201 of 203 here, 363 of 366 on the other three);
- log10 |d_r|/|d_l| runs from -3.5 to +3.4 with median -0.07, a bell around 0 (52 of 203 within a quarter of a
  decade of equal size), and the same shape on the other three machines;
- of the 114 merges whose two drifts have different ages, the newer one is the smaller in 61: a coin;
- the closest merges already cancel to 10^-2.4, 10^-1.7 and 10^-1.5 of the larger drift.

So the two drifts at a merge have comparable sizes, and how close their sum
comes to 0 is spread smoothly: the same cancellation question as before, with no ordering to exclude it. This
closes item 47 of leads-50-20261207 (lower odds) as a negative result; the F05 plan stays in the orbit tier.

### Can the twin window condition be proved? (seventh pass, 9 December 2026)

The ten *F05 twin* pairs (tables differ only in D1 and F0, frame A; `py/gen_twins.py`, `Twin.lean` in each pair's
folder) halt together under NoBad: every D-reads-1 entry with a 0 on its left is inside the pair's window (`0 0 D>1`
for seven pairs, `1 0 0 0 D>1 1` for the three where one twin has F0 = 0LE). NoBad does not exclude halts (`1 D>1`,
where both halt), so it is a different question from non-halting. It is not an easier one:

- **No local tie.** `py/twin_tree.py` explores every tape around `0 D>1` (lazy branching, up to 16 cells, 400 steps):
  some contexts make one twin halt within 30 to 35 steps while the other runs on, so no larger window works for every tape.
- **The twins can part for good on block tapes.** `py/twin_ctx.py` classifies the F-entries of 200 random block lists
  per pair (3·10^5 steps each, 300 known cells, 60,000 steps of lookahead): 96 to 100% resync or halt together,
  1 to 8 per pair do not. In one (pair 0, list [25, 1, 10, 0], bad entry at step 1,342) the two runs share no
  configuration after step 1,339 within 3·10^5 steps. Over 3,000 random lists (2·10^6 steps) no list made exactly one twin halt (41 made both halt).
- **A bad entry needs a drift near 0, like a halt.** `py/twin_bad_danger.py` repeats the `f05_danger.py` scan (event-60
  list, blocks (a, b) at positions 1 and 2, 12 more left-end events) and records the first bad entry
  (`data/twin_window/bad_danger_event60_pos1.txt`). For the three window-`0 0 D>1` pairs measured the bad classes
  (a mod 18, d) are exactly {(14, 0), (14, 2)}; for the two window-`1 0 0 0 D>1 1` pairs measured, 22 to 23 classes with d in [-32, 4]
  (one at -158). The real runs' F-entries are all inside the window.

So NoBad is a near-cancellation window on the drifts, of the same Collatz type as the halting question (the fifth and
sixth passes show no residue or size ordering keeps drifts out of such a window). For the `0 0 D>1` pairs the target is
smaller than the halting window (two classes instead of six or more), for the other pairs larger. The ties stay
conditional: twenty open machines, not ten questions. Nothing here is a busycoq candidate.

## What is established

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 73,842 cells have been visited and 24,684 of them hold a 1. | `holdouts/triage.json` |
| trusted | **One of 14 machines with the same five-state core.** States A to E of every machine of the family are the core 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_?--- (in frame A); the machines differ in F0 and the start state, and some are mirror images. This one is frame A itself. | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/frames.py`, `py/conjugacy_steps.py` |
| kernel | **The visit rule for every depth.** A *visit* starts with the head in state A on the 0 in front of plain blocks `(10)^b1 1 (10)^b2 1 … 1` and ends when it first steps left of that cell; it never reads the tape on its left. `go_spec` proves, by induction on the depth n and for every left context, that a *clean* visit (a decidable condition: every block it spreads is odd and ≥ 7, every second block nonempty) turns the list l into `go n l` in exactly `goT n l` steps, where `go` is the recursion: spread b1, five visits to [b2+1, b3, …] with the tail bumps +3, +1, +1, +1 between them, then b1−5. It is built from seven rules (PUSH, TURN, TAIL1–4, POP) proved by bbtools.symtm for all counts. | `go_spec`, `push` … `pop`, `lean/Family.lean` |
| kernel | **Its closed form.** `go_closed`: if b1 is odd and ≥ 7 and the later blocks are even, the last ≥ 2 and block i (i = 2..k−1) ≥ 2 + 18·5^i−2, then the visit is clean and gives (b1−5, b2−18, b3−90, …, bk−1−18·5^k−3, bk+12·5^k−2) (a single odd block gains 1); `visit_closed` states it on the tape. With the tail bump after the visit this is the measured round rule (−4, −18, …, +12·5^m−2) for every m. | `go_closed`, `visit_closed`, `lean/Family.lean`; closed step count in `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/cf.py` (trusted) |
| kernel | **Rounds, births and the F-event.** `round1`–`round4`: a clean visit followed by one phase of the tail on its left. `birth`: a visit to a single even block [2k+4] gives [2k+2, 8] in 10k+188 steps (where new blocks come from). `fevent` and `fevent_reads_zero`: the only way into F seen in the runs (a C exit onto the 0 of a phase-1 tail, then C0, D1) makes F read the last cell of a `1000` or of `100`, which is 0 for every q and every tape around. | `round1` … `birth`, `fevent_reads_zero`, `lean/Family.lean` |
| kernel | **The rules hold for this machine's own table.** The rules are proved on the frame-A table `FA.trans`. This machine is frame A; `halts_iff` says that this machine halts from blank tape iff the frame-A table halts from blank in state A, and `visit` restates `go_spec` for this machine. | `halts_iff`, `visit`, `lean/Family.lean` |
| kernel | **The round rule on one and two blocks (first pass).** Eight theorems on the machine's own table: a round on the last block changes it by +2 (+4 from phase 1), on the last two by (−4, +12), for each phase, with exact step counts. Now special cases of the rules above. | `round_m1_p1` … `round_m2_p4`, `lean/Rules.lean` |
| trusted | **The events follow the round rule.** Listing every event (A turning right with plain blocks on its right) and comparing consecutive ones: 30,679 events in 10^9 steps; transitions: same 14,749, same* 4,887, down 6,087, up1 3,934, up2 786, up3 155, up4 32, up5 5, X 43. The few exceptions (X) are the left end, the birth of a new last block, the merge after a block runs out, and the F-events. | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/c/family.c events`, `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/check_rounds.py` |
| trusted | **No halt in the first 10^11 steps.** The exact run-length simulator (macro steps over `(10)^n`, `(1000)^n`, checked against plain simulation) runs 100,000,033,912 steps from blank tape without a halt. It meets 21 left-end events and 13 F-events (first at step 39,734), and at every F-event the cell F reads is 0. | `data/trajectory.json`, `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/trajectory.py` |
| trusted | **No halt in the first 10^12 steps.** The same simulator runs 10^12 steps (about an hour): 13 F-events, at steps 39,734, 84,610, 7,423,096, 61,170,138, 83,341,005, 19,760,364,771, …, 49,599,980,477, 92,401,008,442, all reading 0. | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/rle.py` (`watch`) |
| trusted | **The whole run as an exact map on block lists.** `hybrid.py` runs the machine as a map on block lists: clean visits by the closed form (a theorem), every other visit (small or even first blocks, merges after a block runs out, births, the left end) by the exact run-length simulator, recursively and memoised. It is exact, not a model: against `data/trajectory.json` (100,000,033,912 steps of the machine) it reproduces all 21 left-end events (step and block list) and all 13 F-events (step and cell read). | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/hybrid.py`, `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/hybrid_run.py`, `data/hybrid.json` |
| trusted | **No halt in the first 6.8·10^100 steps.** The exact map runs 6.8·10^100 steps (19 s): 248 left-end events, 138 F-events, every one reading 0 and every one of the proved kind (`010001000100[F]001010101010` (97×); `010001000100[F]001010110101` (41×)). The block list grows to about 40 blocks, block i of size about 5^i. The same run to 1.0·10^200 steps (2 minutes): 505 left-end events, 278 F-events, no halt. | `data/hybrid.json`, `data/hybrid_1e200.txt` |
| kernel | **Merges and the left end, for any inner visits.** For every list and every left context, given only that the nested visits end as clean ones do: SPREAD, CARRY (a visit to [1, c, ...]), the merge of a used-up block (a visit to [3, c, ...] exits in C, the next block 3 longer), the left-end SWEEP (a visit to even blocks) and the round from one left-end event to the next. No state F is used, so they hold for the core of all 40 machines. Not yet: visits to [5, ...] and [0, ...], C exits nested in a parent. | `spread_gen`, `carry`, `merge3`, `sweep`, `run_gap`, `run_end`, `left_end`, `lean/Visits.lean` |
| trusted | **A merge-level accelerator.** `fast.py` runs these rules on lists with no tape and only about 1 visit in 40 on the run-length simulator; the same left-end events and F-events as `hybrid.py` on all 37 list machines to 10^100 steps; 10^200 steps in 6 s. | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/fast.py` |
| trusted | **No halt in the first 10^1000 steps; no drift near the danger window.** 2,555 left-end events, 1,440 F-events, all reading 0. A halt needs a block to run out while its drift is within about 10 of 0 (exact halt scans); the smallest new drift after the 30th event is 2,031,272, and 1,048 over the 37 list machines to 10^300. | `data/f05_danger.json`, `data/f05_timing.json` |
| trusted | **No halt in about the first 10^3127 steps; the window is the same at every depth.** `fastdeep.py` (clean stretches of each left-end round folded in closed form; reproduces the 10^1000 run exactly) runs 7,953 left-end events: 4,413 F-events all reading 0, 20,518 new drifts, none in the danger set, none below 2,031,272. Halt scans at list positions 3 (every residue) and 7 give the same six classes (a mod 18, d) with d in [-10, 0]. | `py/fastdeep.py`, `py/deepjob.py`, `py/f05_danger_depth.py`, `data/f05_deep.json`, `data/f05_danger_depth_p3.json`, `data/f05_danger_depth_p7.json` |
| heuristic | **Where a halt would have to come from.** F is entered only by D1 (D reads a 1 during the left sweep, where a spread block is turned back), and halts only when it then reads a 1. In this run every F-event has the same clean context (`010001000100[F]0010101` (13×)). Random block lists do reach a halting F-event (about 1 in 150 F-entries; e.g. `[15, 31, 17, 59, 31]` halts after 63,153 steps), so the halt is reachable in principle; whether the blank-tape run ever produces such a list is the open part. F-events get rarer as the blocks grow (the top-level round time grows about fivefold per block). | `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/random_lists.py` |
| open | **Does it halt from blank tape?.** Not known. The visit rule is proved for every depth, its closed form, births and the F-event too; what is missing is a proof that the unclean visits of the blank-tape run (merges, small first blocks, the left end) always end in a C exit of the proved kind and never in an F exit onto a 1, that is an invariant on the block lists reached from blank tape. | README.md, Further work |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.051). Right of the start it grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a *bouncer*-like shape) (fitted exponent 0.471). | `tools/py/bbtools/triage.py` |

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/check.sh          # Blank.lean + Rules.lean + Family.lean + StartTwin.lean + Visits.lean
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_family_lean.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- H170624 > holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/Family.lean
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/cf.py                                       # closed form vs the recursion
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/hybrid_run.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1e100                     # exact block-list map, checked against trajectory.json
cd tools/py && python3 ../../holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_lean.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- H170624 > ../../holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/Rules.lean
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/frames.py                                   # the 14 tables are conjugate as claimed
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/conjugacy_steps.py 1e6                      # and the runs agree step by step
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/trajectory.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1e11 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/data/trajectory.json
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_visits_lean.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- H170624 > holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/Visits.lean
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && python3 fast.py check 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1e100; cd -   # rule-level map vs hybrid.py
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && python3 f05_danger.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 60 1 40 400 out.json; cd -
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && python3 f05_timing.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1e1000 out.json; cd -
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && python3 fastdeep.py check 1200 nosteps; cd -   # folded rounds vs fast.py
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && python3 f05_danger_depth.py 60 3 450 40 12 out.json; cd -   # the window at position 3
cd holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py && LR_CKPT=/tmp/ck python3 deepjob.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 7953; cd -   # the deep run (hours; resumable)
cc -O2 -o family holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/c/family.c
./family events 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---:A 1e8 > ev.txt && python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/check_rounds.py ev.txt
./family enter 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1e9 F                                 # the F-events, with the cells around them
```

## Further work

- Done in the second pass: the round rule for every depth (`go_spec`), its closed form (`go_closed`), births and the
  F-event in Lean; the exact block-list map (`hybrid.py`).
- Write the unclean visits as closed rules too (merge `[3, y, ...]` exits C with `[y-1, ...]`; visits with an even
  or small first block; the left end with first block 6 or 8). There are many cases, because an unclean visit
  contains clean and unclean visits at every depth.
- Nonhalting needs an invariant on the reachable block lists showing that every unclean visit ends with a B, A or C
  exit and every C exit lands on a phase-1 tail (the proved harmless F-event), never an F exit onto a 1. The list
  entries are large and grow like 5^i, so a parity/size invariant per depth is the natural candidate; none has been
  found yet.
- The closed step count (`cf.steps`) is checked against `goT` in Python, not proved in Lean.
- Done in the third pass: merge3, the left-end sweep and the left-end round in Lean for any inner visits
  (`lean/Visits.lean`), the rule-level accelerator `py/fast.py`, the danger window and the drift timing. Still open in
  Lean: visits to `[5, ...]` and `[0, ...]` and the C exits nested in a parent (the merge moving up); with them the
  whole run would be a proved map on lists, and the question one about drifts.

<!-- F05 -->

## Family F05: one core, forty machines

This machine is one of 40 holdouts with the same five states. In frame A all of them are `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_??---`: they differ in D1 (0LF or 1LF), in F0 and in the start state. This one is the core itself with D1 = 0LF, F0 = 0RA, started in A. `lean/Family.lean` proves it (`step_img`, `halts_iff`: the machine halts from blank tape iff `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` halts from blank tape in state A).

Shared by all 40 and proved in Lean on each machine's own frame-A table (`lean/Family.lean`, written by `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_family_lean.py`):

- `go_spec`: the visit rule for every depth (a clean visit to [b1, ..., bk] makes five visits to the list without b1);
- `go_closed`, `visit_closed`: its closed form (b1-5, b2-18, b3-90, ..., bk+12·5^(k-2));
- `visit_conserves` (new): a clean visit conserves, for the blocks after the first and before the last, the residue of block i modulo 18·5^(i-2) and the drift b(i+1) - 5·b(i);
- `birth`, `fevent`, `fevent_reads_zero`: the birth of a block, and the harmless entry into F.

**Run (trusted).** The exact block-list map (`holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/f05_run.py`, `hybrid.py`) reaches step 1.0·10^200 without a halt: 505 returns to the left end, 278 entries into F, all reading 0, tape around the head `010001000100[F]001010101010` (189x); `010001000100[F]001010110101` (89x). Its F-events agree with the plain simulation on the first 3e+09 steps (5 F-events). Summary and the first 80 left-end block lists: `data/f05_run.json`.

**Drifts (observed, at left-end events only).** Smallest |b(i+1) - 5·b(i)| after step 10^20: 478842; after step 10^100: 521954. Halting would need a drift near 0 at the moment its block runs out (two exceptional events close together); nothing proved excludes that, so the question stays open.

The (D1, F0) variants and their machines (runs marked with the same letter had the same block list at their last left-end event, observed):

| D1 | F0 | machine | frame | frame-A start | same run | exact block-list map |
|---|---|---|---|---|---|---|
| 0LF | 0LC | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---/README.md) | B | C |  | no halt in 10^200 steps, 214 F-events, all reading 0 |
| 0LF | 0LC | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---/README.md) | A | A |  | no halt in 10^200 steps, 199 F-events, all reading 0 |
| 0LF | 0LC | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---/README.md) | G | E |  | no halt in 10^200 steps, 223 F-events, all reading 0 |
| 0LF | 0LE | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---/README.md) | A | A |  | no halt in 10^200 steps, 214 F-events, all reading 0 |
| 0LF | 0LE | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---/README.md) | B | C |  | no halt in 10^200 steps, 251 F-events, all reading 0 |
| 0LF | 0LE | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---/README.md) | G | E |  | no halt in 10^200 steps, 232 F-events, all reading 0 |
| 0LF | 0RA | **`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`** | A | A |  | no halt in 10^200 steps, 278 F-events, all reading 0 |
| 0LF | 0RA | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md) | B | C |  | no halt in 10^200 steps, 278 F-events, all reading 0 |
| 0LF | 0RA | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---/README.md) | G | E |  | no halt in 10^200 steps, 245 F-events, all reading 0 |
| 0LF | 0RB | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---/README.md) | A | A |  | no halt in 10^200 steps, 200 F-events, all reading 0 |
| 0LF | 0RB | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---/README.md) | B | C |  | no halt in 10^200 steps, 200 F-events, all reading 0 |
| 0LF | 0RB | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---/README.md) | G | E |  | no halt in 10^200 steps, 184 F-events, all reading 0 |
| 0LF | 0RE | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/README.md) | A | A |  | no halt in 10^200 steps, 292 F-events, all reading 0 |
| 0LF | 0RE | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/README.md) | G | E |  | no halt in 10^200 steps, 265 F-events, all reading 0 |
| 0LF | 1LA | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---/README.md) | A | A |  | no halt in 10^200 steps, 214 F-events, all reading 0 |
| 0LF | 1LB | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/README.md) | A | A |  | no halt in 10^200 steps, 292 F-events, all reading 0 |
| 0LF | 1LB | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | B | C | a | no halt in 10^200 steps, 292 F-events, all reading 0 |
| 0LF | 1LB | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---/README.md) | G | E |  | no halt in 10^200 steps, 265 F-events, all reading 0 |
| 0LF | 1LC | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---/README.md) | A | A |  | no halt in 10^200 steps, 192 F-events, all reading 0 |
| 0LF | 1LC | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---/README.md) | B | C |  | no halt in 10^200 steps, 192 F-events, all reading 0 |
| 0LF | 1LC | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---/README.md) | G | E |  | no halt in 10^200 steps, 197 F-events, all reading 0 |
| 0LF | 1RA | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---/README.md) | A | A |  | no halt in 10^200 steps, 240 F-events, all reading 0 |
| 0LF | 1RA | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | B | C |  | no halt in 10^200 steps, 240 F-events, all reading 0 |
| 0LF | 1RA | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---/README.md) | G | E |  | no halt in 10^200 steps, 287 F-events, all reading 0 |
| 1LF | 0LB | [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---/README.md) | A | A |  | no halt in 10^200 steps, 209 F-events, all reading 0 |
| 1LF | 0LB | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---/README.md) | B | C |  | no halt in 10^200 steps, 192 F-events, all reading 0 |
| 1LF | 0LB | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---/README.md) | G | E |  | no halt in 10^200 steps, 211 F-events, all reading 0 |
| 1LF | 0LD | [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---/README.md) | A | A |  | no halt in 10^200 steps, 183 F-events, all reading 0 |
| 1LF | 0LD | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---/README.md) | B | C |  | no halt in 10^200 steps, 183 F-events, all reading 0 |
| 1LF | 0LD | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---/README.md) | G | E |  | no halt in 10^200 steps, 206 F-events, all reading 0 |
| 1LF | 0RC | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---/README.md) | B | C |  | no halt in 10^200 steps, 251 F-events, all reading 0 |
| 1LF | 0RC | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---/README.md) | G | E |  | no halt in 10^200 steps, 232 F-events, all reading 0 |
| 1LF | 0RE | [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---/README.md) | A | A |  | no halt in 10^200 steps, 193 F-events, all reading 0 |
| 1LF | 1LB | [`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA`](../1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA/README.md) | X | F |  | no halt in 10^200 steps, 206 F-events, all reading 0 |
| 1LF | 1LB | [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---/README.md) | A | A |  | no halt in 10^200 steps, 193 F-events, all reading 0 |
| 1LF | 1LB | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | B | C |  | no halt in 10^200 steps, 193 F-events, all reading 0 |
| 1LF | 1LD | [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---/README.md) | A | A |  | no halt in 10^200 steps, 209 F-events, all reading 0 |
| 1LF | 1LD | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---/README.md) | B | C |  | no halt in 10^200 steps, 192 F-events, all reading 0 |
| 1LF | 1LD | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---/README.md) | G | E |  | no halt in 10^200 steps, 211 F-events, all reading 0 |
| 1LF | 1RA | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](../1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | B | C | a | no halt in 10^200 steps, 292 F-events, all reading 0 |

<!-- end F05 -->

<!-- F05 front -->

**The first blocks, followed further (trusted, 27 December 2026).** No halt in the first 2,500 returns to the left end (about 10^976 steps, 1,411 entries into F, all reading 0), and none in the first 150 blocks up to return 10^41.5. The smallest new drift on the way is 1,230,097,234; a halt needs one within about 10 of 0, so the chance of a halt is put below about 1·10^-8 (heuristic). Table for all 40 machines: `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/data/front_family.json` (`py/front_family.py`).

<!-- end F05 front -->

<!-- F05 lazy run -->

## No halt in 10^2000 steps (Lean, 27 December 2026)

`tools/lean/TM/WallBlocks.lean` follows the table of all 40 machines of family F05 on lists of blocks, and proves every
move. A visit changes every block of the list, but here a block only carries the change that the blocks after it still
have to undergo, together with the number of further visits that are certainly clean. So a visit is one operation on the
first block, however long the list is. `lean/WallRun.lean` carries this over to this machine's own table and start state
(`step_wall`, `init_wall`, `bound_of_wall`; written by `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_wallrun.py`).

- `wall_kernel`: no halt in 10^12 steps, checked by Lean's kernel alone.
- `wall_native`: no halt in 10^100 steps (`native_decide`, about a second).
- `wall_far` in `lean/WallRunFar.lean`: no halt in 10^2000 steps (`native_decide` with compiled code,
  `lean/check_wall_far.sh`, about two minutes; not part of `check.sh`).

This is a bound only. Whether two drifts ever nearly cancel later on, which a halt needs, stays open.

<!-- end F05 lazy run -->

<!-- F05 start twin -->

## Start twin: one question with 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---

[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/README.md) and [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md) are one frame-A table started in A and in C. From the fourth left-end event on (step 284 from A, 1241 from C), the start-C run's block list is the start-A run's with the first block 16 longer, so its tape is the other with the word `(10)^16` inserted in the first block. Each round crosses the word twice in the state it entered (spreading the first block and folding it back), so the start-C run is exactly 80 steps slower per round. `halt_together` in [`lean/StartTwin.lean`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/StartTwin.lean) (kernel; `event_rel` is the lemma about block lists, `TM.good_of_rounds` in `tools/lean/TM/Rounds.lean` joins the rounds): if every round of the start-A run keeps the word inside the first block (`RoundGood`), the two machines halt together. That fails only if a round uses up the first block; the two runs' block lists agree at every left-end event to 10^600 steps. See also [EQUIVALENCES.md](../EQUIVALENCES.md).

<!-- end F05 start twin -->

## Pages

- [`pages/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/explainer.html`](../../pages/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/explainer.html)
- [`pages/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/proof-status.html`](../../pages/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`](../1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](../1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->

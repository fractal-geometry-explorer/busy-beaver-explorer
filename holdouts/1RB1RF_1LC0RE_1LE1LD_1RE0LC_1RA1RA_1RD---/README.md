# 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---

bbchallenge id 27795, group G12. Whether it halts from blank tape is **open**. Family: two-level block counter (fast tail of 2s, walker in a list of 5s, rebuilds).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 0RE |
| C | 1LE | 1LD |
| D | 1RE | 0LC |
| E | 1RA | 1RA |
| F | 1RD | --- |


## The picture

At the moments the head is in A on the first blank cell right of everything written: The tape is then blocks of 1s separated by single 0s (`5^4` is four blocks of length 5, `…` an unchanged stretch). The fast counter is the run of blocks of length 2 at the right end, after the last 8: it grows by one block in every round, and each round takes about twice as long as the one before (T′ = 2T + 9 in the regular stretches).

| step | tape | |
|---|---|---|
| 178,406,562 | `6 2 6 5^4 8 8 5^6 11 11 11 17 17 5 5 2 2 2 8 2 11 2^9 8 2 1` | after a rebuild |
| 183,322,686 | `6 2 6 5^4 8 8 5 5 11 5^4 11 11 17 17 … 8 2^5 1` | the 11 walks left |
| 261,981,358 | `6 2 6 5 11 5 8 2 5^9 11 11 17 17 … 8 2^9 1` | it reaches the head |
| 849,298,943 | `6 2 12 5 5 5 8 8 5^8 11 11 17 17 … 8 2^12 1` |  |

Left of it the slow list is made of blocks of length 2 mod 3 (5, 8, 11, 17, …) behind a fixed head `6 2 6`. In each round one walker, an 11, moves one block to the left through the 5s (`5 11 → 11 5`), sometimes merging (`8 11 → … 14`); when it reaches the head of the list the list is rebuilt: the 2s of the fast counter are absorbed into new 5s and a new walk starts with more blocks to cross.

Rebuilds seen at about 2.0·10^5, 1.06·10^7, 1.78·10^8, 1.54·10^9, 5.55·10^9, 1.28·10^10, 2.25·10^10 and 4.36·10^10 steps (direct run to 1.5·10^11 steps, 24 December 2026; no halt, no ninth rebuild yet). After the fourth they no longer space out by a factor of ten: a rebuild does not reset the round length, so each new walk starts with longer rounds and has fewer doublings to make.

## The block-list machine

`py/blocksim.py` computes rounds on the list of blocks instead of the tape (24 December 2026). Its two rules and the head collapse are proved in Lean (`lean/Calls.lean`, below); the program itself is checked against direct simulation, not verified.

**Calls.** A round is one *call* on the list, after which a block of 2 is appended. Two rules cover lists that end in a block of length 2 mod 3:

| the list ends in | one call does |
|---|---|
| `x, 6m+5` | `x+6, 5^m`, and nothing happens further left |
| `w, 6m+2` | two calls on the list without the last block, then that block becomes `2, 5^m` |

So a block 6m+5 merges into its left neighbour in exactly 2^m calls (`x, 6m+5 → x+6m+6`), and a block 6m+2 passes two calls to the left every 2^m calls and is itself again after them. A block of 2 doubles the calls: a round on a list ending in k blocks of 2 makes 2^k calls on the rest, which is the doubling of the round length, and the walker 11 is a block that needs two calls to merge. The simulator does N calls in bulk with these rules.

**Pending calls.** While a call is running, the blocks to its right are stored on the tape as a stack of frames: `01p` for the innermost and `10p` for the others, each followed by `10` repeated (b−2)/2 times for a block of length b; p says whether the block's second call has started. Everything the two rules do not cover (the head `6 2 6+3h`, blocks of length 0 mod 3, the returns that pop this stack) is simulated cell by cell in a small window of the tape and memoised on the window's contents. A window result is used only if the head never left the window, so that part is exact.

**Checks.** `check` and `checkfile`: all 142 rounds of the direct run to 1.3·10^11 steps are reproduced, with about 8,000 simulated cell steps in total. `selftest`: 23,724 random lists agree with direct simulation, 5,588 of them halting. `rules`: the two rules agree with rule-free window simulation for blocks up to 209.

**The run.** From the round tape `9 2 2 1` at step 124 the simulator ran 13,591 rounds in 25 minutes with no halt (`py/blocksim-collapses.tsv`). A round done by the rules alone on a list ending in k blocks of 2 takes more than 2^k steps, and the largest such k was 1732: the run covers more than 2^1732 (about 10^521) steps. The list then has 6,573 blocks.

**One pass per round** (26 December 2026). N calls on a block 6m+2 are 2·ceil(N/2^m) calls on the list left of it, and what becomes of the block depends only on N mod 2^m. Lean: `even_bulk` in `lean/Twin.lean`. So a round goes through the list once from right to left, where the first version of the program split the N calls again and again. The new version gives the same lists as the old one (700 rounds of this machine, 906 of the next one) and passes `check` (59 rounds), `selftest` (28,657 random lists, 6,725 of them halting) and `rules`.

**The other machine with this table.** `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` halts from blank tape if and only if this table halts from the round tape `3 2 1` (`twin_halts`, `lean/Twin.lean`, kernel only). Its run on lists of blocks is in [its own folder](../1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/README.md).

**The rebuild.** It takes two rounds. In the first the walker reaches the head: `6 2 6 11 … → 6 2 12 5 …`. In the second the head absorbs the blocks behind it, 12 → 18 → 24 → 30, until nothing is left between it and the stack; the bare head `6 2 30` then unfolds (`6 2 30`, `6 2`, `6`, `3 5`, `9 2`, `9`), the list is written again as `6 2 6 5 5 5 5 8 …`, and a block of odd length 0 mod 3 (9, 15, …, 45) travels right through it. In all 33 rounds with a bare head after the first two, the head reached exactly 30.

**Where it could halt.** A bare head followed only by blocks of 2 halts once there are enough of them (`blocksim.py halts`; `.` the round ends, `H` halt, `?` no end found, k = 0 … 24 blocks of 2):

```
 h=0  6 2 6    ..???????????????????????
 h=1  6 2 9    ..HHHHHHHHHHHHHHHHHHHHHHH
 h=2  6 2 12   ......HHHHHHHHHHHHHHHHHHH
 h=3  6 2 15   ....HHHHHHHHHHHHHHHHHHHHH
 h=4  6 2 18   ..HHHHHHHHHHHHHHHHHHHHHHH
 h=6  6 2 24   ....HHHHHHHHHHHHHHHHHHHHH
 h=8  6 2 30   ......HHHHHHHHHHHHHHHHHHH
```

So each rebuild is a real chance to halt. In the run the frames nearest the head at the collapse are never blocks of 2: the first is an 8 in its second call, the second a long block (128 from round 78 on) in its first call. With those two kept and everything after them replaced by random frames, 0 of 6,300 collapses halt; with neither, 12 of 300 do (`blocksim.py collapse`).

**A frozen left part.** From one rebuild to the next the lists agree on a growing number of blocks at the left: 16 blocks at round 204, 88 at round 427, 253 at round 1,650, counted just before the collapse. The first 22 frames at the collapse have been the same since round 218. Before each rebuild the list now begins `6 2 12 5 5 5 8 8 5^16 11 5 5 8 8 8 5 8 2 2 5 8 5 8 2 2 5 5 5 14 …`.

**Proved in Lean (`lean/Calls.lean`, kernel only, every block size, every surrounding tape).** A call starts with the head in C on a separator with `0 1` right of it, and is done with the head in A on a 0 with `0 1` left of it.

| theorem | statement |
|---|---|
| `odd_call` | a call on a block 6m+5 fills the separator left of it (the block on its left grows by 6) and leaves m blocks of 5; nothing further left is read |
| `even_call` | a call on a block 6m+2 makes two calls on the tape left of it, then leaves `2, 5^m` |
| `round` | one round of the run is one call on the list, and appends a block of 2 |
| `odd_merge` | 2^m calls merge a block 6m+5 into the block on its left |
| `even_period` | 2^m calls on a block 6m+2 make two calls on the tape left of it and leave the block as it was |
| `even_bulk` (`lean/Twin.lean`) | q·2^m + r calls (1 ≤ r ≤ 2^m) on a block 6m+2 make 2q + 2 calls on the tape left of it, and what they leave right of that depends only on m and r |
| `fixed_part_halts'` (`lean/FixedPart.lean`, `native_decide`) | a list that begins with 20 blocks of the fixed part and ends in 23 blocks of 2 halts after 2,461,508 steps |
| `head_fills` | fifteen calls turn the head `6 2 6 5 5 5 5` into `6 2 30` |
| `head_collapse` | the sixteenth call, made while the 8 behind the head is in its second call and the block behind that in its first, with four blank cells left of the head: 278 steps later the head is `6 2 6 5 5 5 5` again, four cells further left, followed by `8 2 9`; no halt |

So the list is a counter in which blocks 6m+2 are digits with period 2^m and blocks 6m+5 are carries on their way left, and the head is a 16-step cycle whose last step is safe when the two blocks behind it are as stated. In the run, 27 of the 29 collapses of `6 2 30` in the first 900 rounds have that form, all those from round 15 on.

**Why the left part is frozen.** After the collapse the 9 takes six cells per call from the odd block on its right (`9 119`, `15 113`, …, `123 5`, `129`) until it is one longer than the long block that was pending; `2 129` then becomes `8` and that long block again, part merged (`8 5^16 11 5 5`, which merges to 128). A collapse therefore puts back the head, the 8 and the long block, and the same sixteen calls follow. This part is observed, not proved.

**What keeps the run from halting (measured, not proved).** The frozen part is not an invariant by itself. Keep only its first K blocks, put 8 random digit blocks and a tail of 2s after them, and some rounds halt (`blocksim.py nested K`). Every one of those halts is in a round where the bare head is called a second time before the round has ended:

| K | rounds with one bare-head call | halts | rounds with two or more | halts |
|---|---|---|---|---|
| 9 | 16,951 | 0 | 8,477 | 5,608 |
| 20 | 10,863 | 0 | 490 | 219 |
| 48 | 3,445 | 0 | 0 | 0 |
| 60 | 2,046 | 0 | 0 | 0 |

In the run from step 124, no round among the first 1,230 has a second bare-head call. The likely reason is capacity: the head is called again only after the blocks behind it have absorbed a fixed number of calls, and that number is large and settles as the part freezes: 2^22.8 calls for the first 28 blocks, 2^31.8 for 60, 2^55.8 for 100, 2^134.8 for 200 (`blocksim.py capacity`). A halt would need one round to send that many extra calls to the left after a collapse. So the odds of a halt fall quickly from one rebuild to the next, but this is a statistical argument: a proof needs a bound on the calls a round makes after its collapse, against a list that keeps growing.

**Not understood.** Blocks of even length 0 mod 3 (6, 12) also appear away from the head. They are pushed on the stack like the 6m+2 blocks and then turn into a four-cell token `1011` that walks right through the frames. On made-up lists such a walk can halt (`6 2 6 5 5 11 5 6 2 2 2 2`); in the run it never does, and why is not decoded. The head `6 2 6` followed by two or more blocks of 2 does not end its round at all (the tokens pile up on the right); the run never gets there.

**The table above depends on the blocks of 2 at the end** (26 December 2026). Its lists start with 6 to 30 blocks of 2, more than the run can build up before a rebuild, and that surplus causes the halts: 20 blocks of the fixed part of `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` followed by 23 blocks of 2 halt after 2,461,508
steps (`lean/FixedPart.lean`, `native_decide`), and so do 60 of its blocks followed by 75 or more blocks of 2 (`blocksim.py`, first round). So the fixed part is not an invariant that excludes a halt, whatever its length. [The other folder](../1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/README.md) shows what
protects the run instead: the number of calls the list takes before the head is reached stays far from 0 after every rebuild.

**Odds** (rough, not a proof). By that measure, worked out on the other machine's run on the same rules, a halt is well below 10^-20.

## A long proved run (27 December 2026)

**No halt in the first 2^8,000 steps** (more than 10^2,408), proved in Lean with `native_decide` (`runs_far`, `lean/LongRun.lean`, 9 minutes,
1 GB). The block-list simulator had reached 2^1732 steps (computed, not proved), and Lean 10^9.

The run does not use the block lists. It is the program of `tools/lean/TM/Stream.lean`, which is proved for every machine and gets no rules:
it cuts the tape into blocks of 6 cells, follows the states in which the head crosses each cut, and repeats whole cycles of crossings at once. The
[README](../1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/README.md) of `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` says how. The settings matter here: with 6 cells and guesses that look 12 crossings back
it runs far, while most other settings are stuck early.

This is a bound. Whether the machine ever halts stays open.

## What is established

**Proved in Lean, kernel only** — The halting configurations: The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)

**Proved in Lean, kernel only** — No halt in the first 10,000 steps: The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)

**Proved in Lean, kernel only** — Three rounds of the run, for any tape further left: Three consecutive rounds of the run from blank tape (between moments the head is in A on the first 0 right of everything written), each proved for every tape left of the cells it visits, with its exact step count. (`lean/Rounds.lean` (generated by `py/gen_rounds.py`))

**Proved in Lean with `native_decide`** — No halt in the first 10^7 steps: The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)

**Computed (trusted C/Python)** — No halt in the first 10^9 steps: The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 287 cells have been visited and 213 of them hold a 1. (`holdouts/triage.json`)

**Computed (trusted C/Python)** — No halt in 10^9 steps; rebuilds: Direct simulation. The fast counter is the run of blocks of length 2 at the right end, after the last 8: it grows by one block in every round, and each round takes about twice as long as the one before (T′ = 2T + 9 in the regular stretches). The slow list was rebuilt at about 2.0·10^5, 1.06·10^7 and 1.78·10^8 steps; between rebuilds each round makes one local change in it. (`tools/c/tmrun.c` (`at A R`))

**Heuristic / observed** — Two-level counter: Left of it the slow list is made of blocks of length 2 mod 3 (5, 8, 11, 17, …) behind a fixed head `6 2 6`. In each round one walker, an 11, moves one block to the left through the 5s (`5 11 → 11 5`), sometimes merging (`8 11 → … 14`); when it reaches the head of the list the list is rebuilt: the 2s of the fast counter are absorbed into new 5s and a new walk starts with more blocks to cross. Not shown for all sizes. (`README.md`)

**Proved in Lean, kernel only** — The two call rules, for all block sizes: `odd_call`, `even_call`, `round`, `odd_merge`, `even_period`; see the table above. (`lean/Calls.lean`)

**Proved in Lean, kernel only** — The head cycle: fifteen calls fill the head, the sixteenth rebuilds it without a halt when an 8 in its second call and a longer block in its first are pending (`head_fills`, `head_collapse`). Not proved: that every collapse has this form. (`lean/Calls.lean`)

**Heuristic / observed** — Block-list simulator: 1,651 rounds, more than 2^244 steps, no halt: see "The block-list machine" above. The two call rules are proved (above); the program is tested against direct simulation, not verified. (`py/blocksim.py`, `py/blocksim-collapses.tsv`)

**Heuristic / observed** — The rebuild, decoded: every rebuild is a collapse of the head `6 2 30` under a stack of pending calls whose first two frames keep it from halting (0 of 6,300 random trials); the left part of the list is frozen from one rebuild to the next. Not proved. (`py/blocksim.py halts`, `collapse`, `run`)

**Open** — Does it halt from blank tape?: Not known. See the heuristic claims above for what a halt would need.

## For later

Bound the calls that a round sends to the left after its collapse, and compare with the capacity of the list there: a proof that a round never calls the bare head twice, together with a proof that a round with one collapse cannot halt, would settle the machine. First smaller step: prove the walk of the 9 after a collapse (six cells per call, ending as `8` and the long block). Count steps exactly in the simulator (now only the bound 2^k per round).

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/lean/check.sh
holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/lean/check_long.sh     # the long run with compiled code (9 minutes, 1 GB)
gcc -O2 -o triage tools/c/triage.c && ./triage 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- 1000000000
python3 holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/py/blocksim.py check        # also: selftest 100, rules, halts, collapse, run 600
```

Pages: [`explainer.html`](../../pages/holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/proof-status.html).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`](../1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/README.md): rename A→D, B→E, C→F, D→B, E→C, F→A; it is this table started in state F

<!-- end of related machines -->

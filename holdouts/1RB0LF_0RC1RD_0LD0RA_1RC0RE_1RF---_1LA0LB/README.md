# 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB

bbchallenge id 79385. A six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The tape is a sea
of `1010` holding *trains*, stretches of a second sea `1110 1110 ...`; the head eats the nearest train one word per
sweep, and a rare trip to the far left end turns every stretch of sea back into a full train, like a counter that
counts down and is reloaded. Lean proves a halt needs the word `A>0 1 1 1`: A stepping into the front of a train.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 0RC | 1RD |
| C | 0LD | 0RA |
| D | 1RC | 0RE |
| E | 1RF | --- |
| F | 1LA | 0LB |

## What it does

**Two seas.** Most of the tape is the sea `1010...`; the rest is *trains*, stretches of the second sea `1110 1110
...`, separated by short markers. The left end is fixed (cell −14); the right end grows by 2 cells per sweep. The
head lives at the right end and sweeps left, as far as the nearest train, and back.

**One sweep eats one word** (`sweep_train`, kernel, for all a, b and every tape L left of the train):

    L 1110 (10)^(b+1) 110 110 (10)^(a+1) 11 C> 0^inf
      --(8a + 8b + 76 steps)-->
    L 1010 (10)^(b+1) 110 110 (10)^(a+2) 11 C> 0^inf          i.e.  L (10)^(b+3) 110 110 (10)^(a+2) 11 C>

The last word `1110` of the train becomes `1010` (one cell flips), so the train loses one word and the sea in front
of it gains two; the right end gains two cells. So the time between two right-end records grows by 24 steps per
sweep while one train is being eaten (the tape grows by 2 cells and each cell costs about 12 steps per round trip).

**A counter that counts down and is reloaded.** The trains sit at fixed distances from the left end. Sampled at the
right-end records (`py/trains.py`), the head eats the nearest train word by word; when it is gone the head goes on
to the next one, and so on. New trains appear in bursts: a trip that goes further than the nearest train turns the
sea it crosses into trains. At step 2,510,806, after the last train (5 words, at the left end) had been eaten, one
trip to the left end reloaded the whole tape: trains of 397, 37, 69, 9, 13, 12, 15, 13, 7, 2, 2, 2, 2, 3 and 5
words, each stretch of sea filled to the next marker, most of them one or two words longer than before. Then the
eating starts again. The trips that come near the left end are the rare carries (`c/deepR.c`, the leftmost cell
reached per doubling of the step count): the reload at step 2,510,806 went to cell 126; up to 1.3·10^8 steps
trips came within 1,000 cells of the left end in every doubling (down to cell 486), after that only twice: cell 378
(between 5.4·10^8 and 1.1·10^9 steps) and cell 936 (between 1.7·10^10 and 3.4·10^10); in the other doublings up to
6.9·10^10 the head stayed right of cell 6,600.

**Where it could halt.** It halts on `E1`. E is entered only from `D1`, D only from `B1`, and B from `A0` or from
`F1` (which writes the 0 that D would then read). So **three steps before a halt the head is A on a 0 followed by
`1 1 1`** (`halt_needs_A0111`, kernel): A, moving right, steps onto the 0 just in front of a train word `111`. In
the run A meets `0 1 1 0` (the same with an ordinary junction) about 8,500 times in 3·10^8 steps, at the markers
and the trains' edges, but never `0 1 1 1` (`c/a011.c`). Whether a reload or a carry can ever bring A to the front
of a train in that phase is the open question.

## The exact map (25 December 2026)

Read the tape, left to right, as a word in five tokens: `s = 10`, `T = 1110` (one car of a train) and the markers
`m = 110110`, `a = 11011110`, `b = 110100`. A segment is `marker T^t s^j`. One trip of the head, from a new cell at the right
end to the next one, does this:

1. **Eat.** The head runs left over plain segments (only `s`) to the nearest `T` or `a`. It turns `T` into `s s`, or `a` into
   `m s`. The last segment gets one more `s`.
2. **Reload.** If it meets a `b` first, `b` becomes `a`, and the plain rows right of it are rewritten in one pass to the right.
   The first row loses one `s`. A row of `2t` becomes `T^t` with `m` behind it, and the next row is taken whole. A row of
   `2t + 1` becomes `T^(t+1)`; then the head eats three times, writes a `b`, and the next row loses one `s`. At the right end a
   row of `2t` ends as `T^t s s`, and a row of `2t + 1` as `T^t`, one more eating, and `m s`.

So a row of `2t` turns into a train of `t` cars and is eaten back into a row of `2t`, slightly changed: rows are kept, new rows
appear only at the right end, and the markers count like the digits of an odometer. This is why the lengths left behind nearly
double, and why trips to the far left are rare.

- **Kernel** (`lean/Trains.lean`), for every word and whatever stands left of it: `next_run` (if the map `next` is defined, the
  machine makes that trip); `start_A` (this machine reaches the word `gA` at step 14,025); `start_E` (the same table started in
  state E, which is the holdout `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`, reaches `gE` at step 21,931); `not_halts_A`,
  `not_halts_E`: **if the map stays defined from that word, the machine never halts**. It is undefined only when the three extra
  eatings, or an odd end, run into another `b` or the end of the word, or a row has length 0: that needs rows of a few cells.
- **Kernel**: `bad_halts`: a word that ends in `b s^6 b m s^n` halts, for every `n >= 1` and whatever stands on the left. So
  halting tapes of the normal shape exist, and a proof must use the lengths of the rows.
- **Trusted** (`py/train_map.py`): the map and the machine agree cell by cell for 700 trips from both starting words. Run with
  big numbers it stays defined for more than 400,000 reloads from each start. The number of trips then has about 30,500 digits,
  and the last trains have about 2^100000 cars.
- **Only the last row matters** (kernel, `not_halts_sister_of_last`, proved in the folder of the holdout with the same table): this machine never halts unless a reload reads 0, 2 or 4 in
  the last row, or the head turns just before the last row at the only marker `b` left. The rows before it change by at most 3 per reload and never get short. See
  [One row decides](../1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/README.md#one-row-decides-25-december-2026).
- **Trusted** (`c/rows.cpp` there): followed for 10,000,000 reloads, more than 10^756304 steps, without either case. The last row then has 2,512,473 binary
  digits. The longest series of odd last rows was 23; using up the markers `b` would take a series that grows exponentially with the number of rows. This is not a proof.

## Status and evidence

**Lean, kernel** (`lean/Halt.lean`): `halt_needs_A0111`. **Lean, kernel** (`lean/Rules.lean`, written by
`py/gen_rules.py` with `bbtools.symtm.prove`): `sweep_train`. **Lean** (`lean/Blank.lean`, generated):
`step_none_iff`, no halt in 10^4 steps (kernel), 10^7 (`native_decide`).

## Whole runs at a time (25 December 2026)

A second set of rules, found separately and proved in the folder of the holdout with the same table
([`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`](../1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/README.md#whole-runs-at-a-time-25-december-2026), `lean/Stack.lean` and
`lean/Runs.lean`), sums these trips: one rule eats a whole train. It adds two things to the map above.

- **Kernel**: `size_ok`: the number of trains never goes down. In the words of this map: left of the train that is being eaten, the row
  before every `a` and `b` is `s^6` and the row before every `m` is empty, so the state is a stack of trains and a list of plain rows.
- There is a second way for the map to fail, besides rows of a few cells: the head may find no `b` at all on its way left. That would need a way left past
  every train of the stack. After 440,581 reloads the stack has 220,693 trains and a third of the markers are `b`; from reload 100 on the head never
  passed more than 22 trains in a row (trusted computation).

**Kernel**: `not_halts_sister_rules` there: this machine never halts if those rules always have an answer from step 14,025 on.

**Lean, kernel** (`lean/Trains.lean`): the exact map, see above.

**Computed (trusted)**: no halt in the first 10^11 steps (`c/deepR.c`, direct simulation, which also gives the
leftmost cell reached per doubling of the step count); `c/a011.c` counts the near misses `A>0 1 1`.

**Open**: whether the last row is ever 0, 2 or 4 when it is read, or uses up the last marker `b`.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/lean/check.sh
cd holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB
python3 py/train_map.py 20                                                       # the exact map, both starts, a minute
python3 py/gen_rules.py > /tmp/Rules.lean                                        # regenerates lean/Rules.lean
gcc -O2 -o snapR c/snapR.c && ./snapR 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB 3000000 1 C > s.txt && python3 py/trains.py s.txt
gcc -O2 -o deepR c/deepR.c && ./deepR 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB 1000000000
gcc -O2 -o a011 c/a011.c && ./a011 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB 300000000
```

## No halt in the first 2^163000 steps (27 December 2026)

A wide tape takes long to write: from blank tape a 1 in cell i needs at least i steps (`time_ge_l` in
`holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/lean/Width.lean`, kernel). Every stage of the stack model (`Stack.lean`) has the start word at its far left end,
`wd s` cells from the head (`cfg_l_wd`), so if the rules reach a stage `s` the run from blank tape is defined for
`wd s` steps with no halt (`runs_of_rules`; for this machine `runs_of_rules2`, through the renaming of states `ren_steps`). The widths grow
exponentially in the number of rules. By `native_decide`: 1,000,000 rules give at least 2^54400 steps (`sister_no_halt_native`, in
`check.sh`), and 3,000,000 rules give at least 2^163000 steps, more than 10^49,067 (`sister_no_halt_long` in `holdouts/1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/lean/Long2.lean`;
`check_long.sh`, compiled code, about a minute and 7 GB of memory). Before this the proved bound was 10^7 steps.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.0; right: sqrt,
exponent 0.514). After 1,000,000,000 steps: 47,842 cells visited (14 left of the
start, 35,601 right), 29,338 ones.

- right, step 970,239,288: `1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1^3 0 1^3 0 1^2 0 1^2 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 `
- right, step 985,942,446: `1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 0 1^3 0 1^3 0 1^2 0 1^2 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1^4 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^2 0 1 0^2 1^3 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 5.03x10^702 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.11x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 9,694 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB 400
```

## Pages

- [`pages/holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/explainer.html`](../../pages/holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/explainer.html)
- [`pages/holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/proof-status.html`](../../pages/holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/lean/check.sh
```

## For later

Show that no row near the right end ever shrinks to a few cells. A row can be halved again and again if its length is divisible
by a high power of 2, so this is a question about divisibility, as for other Collatz-like counters.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`](../1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/README.md): rename A→C, B→D, C→F, D→E, E→A, F→B; it is this table started in state E

<!-- end of related machines -->

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^68 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
124 rules, each rewriting a stretch of tape around the head (words and runs with open counts), whatever lies beyond it.
The kernel checks every rule against the machine and then runs the table for 20,480 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.

# 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---

bbchallenge id 131775, one of the six-state holdouts (group G06: one side of the tape stops growing, the other grows
like a square root). Whether it halts from blank tape is open. Its tape is a list of blocks of `10`s with short separators; each sweep the first block grows by one and single units move between neighbouring blocks, a carry-like pattern that has not been reduced to a rule yet.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 0RD |
| C | 1LD | 0LD |
| D | 1RA | 0LC |
| E | 1RA | 1RF |
| F | 1RA | --- |

## What it does

The tape grows to the left; the right end stopped growing. Three million steps in it reads, from the left,

```
D> 0 (10)^129 0 (10)^191 1 (10)^255 0 0 0 (10)^158 1 (10)^159 0 0 0 (10)^429 1 (10)^94 0 0 0 (10)^86 1 ... 1 1 0 0 (10)^28 1 1
```

a list of blocks `(10)^x` separated by `0`, `0 0 0` or `1`. The head crosses the whole tape every sweep (states A and
E run right across the blocks, shifting them by one cell, C and D run back; `a_right`, `e_right`, `c_left`,
`d_left`). Over consecutive sweeps the first block grows by one, the separators `0` and `0 0 0` swap, and single
units pass between the two blocks on either side of a separator: (10)^191 1 (10)^255 becomes (10)^192 1 (10)^254,
then (10)^193 1 (10)^253 a few sweeps later. Every so often the first block is cut off and the list shifts (a new
block appears at the left end).

**The tick is a binary increment** (exact rule, checked sweep for sweep). At each left turn the tape is

```
0^inf D> 0 (10)^a  s1 (10)^b1 1 (10)^c1  s2 (10)^b2 1 (10)^c2  ...  tail
```

Each pair `(10)^b 1 (10)^c` is a digit, and its separator says its value: `0` is a 1 and `0 0 0` is a 0. One sweep
adds one, starting from the left:

- every leading digit 1 becomes 0 (its separator becomes `0 0 0`, and c loses one `10`);
- the first digit 0 becomes 1 (its separator becomes `0`, and b gains one `10`);
- a gains one.

The sweep takes exactly `6 + 4a + 8(b1 + ... + bn) + 4(c1 + ... + cn) + 8n` steps, where n is the number of digits
passed. The head turns back at the digit that becomes 1, so a sweep only goes as far as the carry.

`py/ticks.py` checks this on the output of `c/blocks.c`. Of the 25,117 sweeps in the first 3·10^8 steps, 24,787
follow the rule with exactly this step count. The other 330 are events:

- **Merge** (25 sweeps): the carry passes a digit whose c is 1. When the next digit is a 0, the two digits merge:
  `(10)^b 1 (10)^1` followed by `0 0 0 (10)^b' 1 (10)^c'` becomes one digit 0, `(10)^(b+b'+2) 1 (10)^c'`. This
  holds in 22 of the 25 cases.
- **End** (145 sweeps): the carry passes every digit. The first block a is then cut off and becomes a new digit,
  and the roles of the separators shift.
- **Irregular** (160 sweeps): the tape is not of the form above. These are mostly the few sweeps right after an
  end event, with separators `0 0` or `0 1` in the tail.

So the machine is a binary counter whose digits carry two block lengths. b counts how often a digit went 0 to 1, and
c runs down each time it went 1 to 0. The events (merge and end) are rare and are what keep the list changing.

## The counter, run far (December 2026)

This machine's table is the table of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- with the tape mirrored and the
states renamed (A→D, B→A, C→B, D→C), started in what is that machine's state D. So the two holdouts run the same
counter from two different starts. The counter is worked out in
[that machine's README](../1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/README.md#the-counter-december-2026). In this machine's orientation:

- the tick above is that README's carry rule, proved there in Lean for every digit list (`H83065.carry` in
  `../1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/lean/Counter.lean`, for the mirrored table; the renaming is `H131775.table` in `FarRun.lean` there);
- the *merge* events are drops (a digit whose c runs out merges with its neighbour, busycoq Sk1Class2_v2's
  `Mdrop_spec`);
- the *end* events are overflows: the carry passes every digit, or reaches a *wall*, a digit 1 whose first block is a
  single `10`. Busycoq's TM10 (Sk1Class2_v2), which differs from this table in one transition, passes such a digit;
  this table turns the carry back there, and the digits below overflow as if the tape ended.

`py/counter.py` in that folder jumps from special sweep to special sweep in closed form and runs each special sweep
on the real table; it matches a direct simulation exactly to 2·10^9 steps. From this machine's start it ran 15
minutes to **step 2.2·10^691 (2^1131 sweeps) without a halt** (`python3 holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/py/counter.py run D 900`;
exact count in `../1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/data/counter_runs.json`). This is a bounded run and says nothing about later steps.

Unlike the other start, here sweeps that pass a digit whose fuel is down to its last unit (rare events) keep happening near the far end of the
tape all along. Neither busycoq proof of the class carries over directly: the halting method of `Sk1Class2_v4.v`
needs a halt within reach, and the invariant of `Sk1Class2_v2.v` assumes that every digit 1 can be passed.

**Proved** (`native_decide`, 27 December 2026): no halt in the first **10^2500** steps from blank tape. The run is replayed with
the rules of the counter that are proved in Lean for every size, and the plain carries still ahead at the end give the
number of steps (`H131775.far_run_big`, `../1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/lean/FarRunD.lean`; a short version with 10^100 steps is
`H131775.far_run` in `FarRun.lean` there). The mirror and the renaming of the states are part of that proof.

## What a halt needs: the word `111` (27 December 2026)

**Proved** (Lean, kernel only, `halt_needs_word` in `lean/NeedsWord.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
Look at the tape whenever the head is at the left end: state D on a 1, blank tape beyond. If the run from blank tape halts,
then at its last such visit the word `111` stands on the tape, read from the head to the right. From any
tape without the word, whether the run makes it or not, the machine comes back to the left end before it can halt.
The certificate has 895 local situations.

**Computed** (`tools/foursweep/word_run.cpp`). In the first 10^10 steps the word is on the tape at none of the 138,696 visits.
Written into the tape at such a visit, at a random place, the word leads to a halt before the next visit in 210 of 1,000 trials.
So the word is dangerous, and a proof that this machine never halts can aim at one statement: the run never builds it.

## Status

**Open.** The tick is proved for every digit list (in the mirrored table, see above), and the events are classified (drop, overflow, wall, rare), but no invariant over all of them is known, and the overflow and wall events are not proved as rules. The machine can halt only in F reading 1 (`step_none_iff`); no configuration of the block list is known that leads there.

## Proved in Lean

- `lean/Rules.lean` (generated by `lean/rules.py`), shift rules for the pieces of a sweep:
- `a_right`: A runs right across `(10)^n` (between zeros), shifting it by one cell.
- `a_right1`: the same between ones.
- `d_left`: D runs left across `(10)^n` unchanged.
- `c_left`: C runs left across `(01)^n` unchanged.
- `e_right`: E runs right across `(01)^n`, shifting it back.
- `tick_stop`: the whole tick when the first digit is 0. `0^inf D> 0 (10)^(a+1) 0 0 0 (10)^b 1 R` becomes
  `0^inf D> 0 (10)^(a+2) 0 (10)^(b+1) 1 R` in 4a + 10 steps, for every a, b and R.
- `tick_pass1`: the whole tick with a carry over one digit, in 4a + 8b + 4c + 34 steps, for every a, b, c, d and R.
  `0^inf D> 0 (10)^(a+1) 0 (10)^(b+1) 1 (10)^(c+2) 0 0 0 (10)^d 1 R` becomes
  `0^inf D> 0 (10)^(a+2) 0 0 0 (10)^(b+1) 1 (10)^(c+1) 0 (10)^(d+1) 1 R`.
- `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`) and no halt in the first 10^7 steps.

## For later

- Prove the tick for any number of passed digits (induction over the digits). It needs a forward rule per digit,
  `A> 0 (10)^b 1 (10)^(c+1)` to `(10)^(b+1) 1 (10)^c 1 A>`, which holds in simulation, and the zigzag of the way
  back.
- Pin down the end event and the irregular tail, then run the counter on the digit list (an accelerated simulator).
- Find which block configurations lead to F reading 1.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/lean/check_far.sh FarRunD.lean    # 10^2500 steps, about 10 minutes
```

```sh
gcc -O2 -o blocks holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/c/blocks.c && ./blocks 300000000 0 > blocks.txt
python3 holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/py/ticks.py blocks.txt
```

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/lean/check.sh
```

## Deep exact run

No halt in the first 8.94x10^17 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 894,791,425,702,082,512. It is exact, and at this block size it agrees with the
direct simulator after 2,000,001,530 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/explainer.html`](../../pages/holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/explainer.html)
- [`pages/holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/proof-status.html`](../../pages/holdouts/1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`](../1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

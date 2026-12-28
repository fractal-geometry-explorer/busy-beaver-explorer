# 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB

bbchallenge id 102105. Halting from blank tape is open. The tape is a staircase of runs of `001` separated by `0001`, rewritten by whole-tape sweeps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 0RD |
| C | 0RB | 0LF |
| D | 1RA | 1RE |
| E | 1RC | --- |
| F | 1LC | 0LB |

## What it does

With `a = 0001` and `b = 001`, at left extensions the tape is `C> b a^m b^x1 a b^x2 a ... a b^xk`. Run lengths at
step 5,543,681,176 (`.` marks an `a^2`):

    4 2 2 . 2 4 2 4 2 16 6 6 6 6 6 6 6 6 6 6 6 4 10 10 10 10 10 8 10 12 12 12 12 10 12 10 28 16 16 16 16 16 20 18 ...

rising across the tape in plateaus up to above 120, each plateau usually ending with an outlier. The sweeps
complement the words they cross (`001` <-> `110` and others; these are the Lean rules). The width grows like
1.16·sqrt(t) (31,604 at step 7.39·10^8, 86,428 at 5.54·10^9).

## Status (27 December 2026)

Open. This is the table of `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` started in state D, and everything proved there applies (that folder's `lean/Siblings.lean`). Lean, kernel: the halting configurations, the sweep rules, the rule for one whole cycle for a list of any length, and **halts if and only if the run with whole cycles jumped stops**. Lean, compiled evaluation: **no halt in the first 10^30 steps**. Trusted: no halt in 3·10^7 cycles, about 10^31 steps (`queue_run.cpp`, using the proved cycle rule). Rough model: a halt needs about 17 rare hits on the last two blocks of the row in one cycle; made-up rows can halt this way, and at the measured rates a halt would come only after about 10^150 steps, or never. Missing: a rule for what the far end of the row can become.

## What is proved

- Lean, kernel (`lean/Rules.lean`, from `py/rules.py`): the sweep rules

    L D> (001)^n R -> L (110)^n D> R
    L A> (010)^n R -> L (101)^n A> R
    L B> (100)^n R -> L (011)^n B> R
    L 0 D> (1011011)^n R -> L (1011011)^n 0 D> R
    L B> (1101101)^n R -> L (1011011)^n B> R
    L C> (0010)^n R -> L (1011)^n C> R
    L 0 B> (0100)^n R -> L (1011)^n 0 B> R
    L (1011)^n A> 1 R -> L A> 1 (1000)^n R

- Lean (`lean/Blank.lean`, generated): the halting configurations, no halt in 10^4 / 10^7 steps.

Everything under "What it does" is observation from simulation, not proof.

## Open

Halting. The cycle rule is now known through the shared table (see *Status* above and *Halts-iff through the shared table* below); what the far end of the row can become is not.

## For later

- Follow one full sweep at the level of the run lengths and write the update as a map on the list.

## Reproduce

```sh
tools/c/tokrun 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB 6000000000 a=0001,b=001 L 100000
python3 holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/py/rules.py > holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/lean/Rules.lean
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/lean/check.sh
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.43x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 4 checkpoints, the last at 10^9 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 58 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB 400
```

## Monotone-list screen (5 December 2026)

Observed, not proved ([`../recent-proofs/followup/monotone-list.md`](../recent-proofs/followup/monotone-list.md)). A cycle of the shared table, as seen on 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC (sides mirrored here if this start is mirrored): the last list entry is eaten into a unary
counter at the right end, then one round trip per entry carries each complemented entry across the boundary, where it
comes back 2 longer, paying 1 from the counter per turn; the tape is extended at the far end and the next cycle starts.
A halt needs state B reading 1 with `1 1` on the two cells ahead of it (right of the head), so a `111` ahead of
the head that starts under it in a state other than A; in 10^9 steps state B never has `11` ahead and no `111` is ever right of the head (except
under the head in state A). An order on the list does not come for free: entries are eaten and created at the ends.
A learned closed language with run counters and a backward k-induction from the window language right of the head
(`tools/monolist/`) do not close.

## Halts-iff through the shared table (23 December 2026)

This machine is the table of [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) with the states renamed; its run from blank tape is that
table's run from state D. `holdouts/1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/lean/Siblings.lean` proves, with no hypothesis, that it halts from blank
tape if and only if the accelerated run of `Engine.lean` there (the run-length simulator with the proved conveyor
jump), started on the empty tape in state D, stops (axioms propext, Quot.sound). This does not decide the machine.

## Pages

- [`pages/holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/explainer.html`](../../pages/holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/explainer.html)
- [`pages/holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/proof-status.html`](../../pages/holdouts/1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/proof-status.html)

## Rounds jumped (24 December 2026)

This is the table of [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) started in state D. With the rule proved there for one unit of the counter
(`lean/Round.lean`), `c/round_sim.cpp` in that folder runs this machine to 1.00·10^15 steps (20,413,426 rounds) without a halt.
Exact simulation, not proved in Lean.

Inside Lean (`lean/RoundRun.lean` and `lean/Siblings.lean` there): this machine halts if and only if the run with rounds
jumped stops (`H29687SibD.halts_iff_stops`), and compiled evaluation finds no halt in the first 10^9 steps (`no_halt_D`).
With the rule for a whole cycle, also proved there (`cycle_rule`, `lean/Queue.lean`), it finds none in the first 10^30 steps (`far30_D`, `lean/QueueFarD.lean`, 28 December 2026).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md): rename A→D, B→C, C→B, D→E, E→A, F→F; it is this table started in state E
- [`1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`](../1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/README.md): rename A→B, B→A, C→D, D→C, E→F, F→E and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

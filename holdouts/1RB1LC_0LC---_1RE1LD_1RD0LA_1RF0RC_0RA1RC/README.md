# 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC

bbchallenge id 103901. A bouncer on the left feeds a list of counters (01)^n separated by 1 1 1: at each new cell on the right, the j-th counter from the right loses exactly 2^j, up to a point where the list is rebuilt; when the whole list pays, a new counter is born and the wall is 2^(k+3) - 3.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 0LC | --- |
| C | 1RE | 1LD |
| D | 1RD | 0LA |
| E | 1RF | 0RC |
| F | 0RA | 1RC |

## What it does

The left part `(10)^x` is a bouncer's wall that grows by one cell per sweep (the left side grows like √t). The rest
of the tape is a **list of counters**. Each time the visited part grows on the right (rarely: the right side grows
like t^0.15) the tape reads

    step 233,350,399:  (10)^2461 1^4 (01)^2693 1^3 (01)^3139 1^3 (01)^1283 1^3 (01)^339 1^3 (01)^5487
                       1^3 (01)^1363 1^3 (01)^2621 1^3 (01)^313 1^3 (01)^2778 1^3 (01)^377 101 B>0
    step 378,591,341:  (10)^8189 1^4 (01)^413 1^3 (01)^1669 1^3 (01)^2627 1^3 (01)^1027 1^3 (01)^211 1^3
                       (01)^5423 1^3 (01)^1331 1^3 (01)^2605 1^3 (01)^305 1^3 (01)^2774 1^3 (01)^375 101 B>0

From the right: 377 → 375 (−2), 2778 → 2774 (−4), 313 → 305 (−8), 2621 → 2605 (−16), 1363 → 1331 (−32),
5487 → 5423 (−64), 339 → 211 (−128), 1283 → 1027 (−256), 3139 → 2627 (−512), 2693 → 1669 (−1024), and a new
counter 413 is put at the front, while x became 8189 = 2¹³ − 3.

**The rate law** (measured on the 74 transitions between right extensions from step 8,225 to 2.5·10⁹): counter j
from the right loses exactly 2^j between two right extensions, for every j up to some point; beyond it the
counters are rebuilt (into a different number of counters). In 21 transitions every counter pays, and then always
a new counter appears in front and the wall `x` is 2^(k+3) − 3 (61, 125, 253, 509, 1021, 2045, 4093, 8189, 16381).
Where a rebuild starts is not yet understood: in 28 of the 53 rebuilds it is at the first counter (from the right)
smaller than its rate, or at its right neighbour. A guess, not checked: between left
visits the defects (the `1^3` separators and the phase changes of `(01)`/`(10)`) travel through the background at
speeds that halve from one counter to the next, which would be where the powers of two come from.

In plain words: a binary counter laid out in space, whose j-th digit is a block that drains at rate 2^j, refilled
from the left by a bouncer.

## The list as a binary counter (24 December 2026)

Look at the tape each time the head is back at the left end in state C. It reads

    C> 1 (10)^a0  s1 (10)^a1  s2 (10)^a2  ...  sk (10)^ak

a wall `(10)^a0` and a list of counters `(10)^ai`, each behind a **separator** `si` of one cell, 0 or 1. (The form
with `1^3` between `(01)^n` above is the same list seen while the head is out on the right.) The separators are the
digits of a binary counter, lowest digit first, and one trip of the head subtracts one from it:

- **Drain step.** The separators 0 in front become 1, the first separator 1 becomes 0, the counter behind it loses
  one copy of `10`, and the wall gains two. So counter j is drained once every 2^j trips: the powers of two of the
  rate law. This is `drain` in `lean/Drain.lean`, proved for every number of counters, every size and any tape
  behind the list (the induction over the list is written by hand on top of eleven sweep lemmas proved by symbolic
  runs). It covers 1,264 of the 1,305 visits in the first 2·10^6 steps (`py/lists.py check 2e6`), and all but 535
  of the first 10^9 trips (`c/list_acc.c`, about 10^18 steps).
- **Overflow** (no separator 1 left, measured): the wall becomes a new first counter, the wall starts again at 2,
  and a counter of size 1 is added at the far end: `a0; 0:b1, 0:b2, ..., 0:bk` becomes
  `2; 1:(a0+1), 0:(b1-1), 1:b2, ..., 1:bk, 1:1` (153 of 153 overflows in 3·10^7 trips).
- **Merge** (an empty counter behind a separator 0, then a separator 1, measured): the empty counter disappears and
  its two neighbours join: `..., 0:q, 0:0, 1:b, ...` becomes `..., 1:(q+b), ...` (126 of 126).
- **Rebuild** (an empty counter behind a separator 0, then another separator 0, measured): the trip turns back at
  the empty counter, which is refilled with 1 or 2 copies, and the wall becomes a new first counter as in an
  overflow (124 times). For example `1628212; 0:0, 0:4945705, 1:260859, ...` becomes
  `2; 1:1628212, 0:1, 0:4945705, 0:260858, ...`.

These four events are all that happens in the first 10^9 trips. The list has 27 counters there, from 1 to
4·10^8 copies.

**Where the list halts.** The machine halts exactly when C stands on `0 0 0 0 1` (read off the table: B is entered
only from A on a 0, A moving right only from F on a 0, F only from E on a 0, E only from C on a 0; four steps later B
reads the 1, `halts_two_empty`). On the list this is what happens when the head, on its way out, meets two empty
counters in a row behind separators 0 and then a third separator 0 with a non-empty counter: it steps over one 0
per separator and expects a counter after each. In terms of sizes: counter j empties (its separator turns to 0), and counter
j−1, which is drained next, has exactly one copy left. Small lists of the run's own shape do this:
`3; 0:3, 1:2, 1:2` halts after six drain steps (`small_list_halts`, checked by Lean's kernel), and 76 of the 1,755
lists with at most three counters of at most three copies halt (`py/lists.py halting 3 3`).

So the drain law cannot decide the machine by itself. Whether it halts depends on the sizes: two neighbouring
counters have to run out together, exactly. Between events the sizes change by fixed amounts per trip, and at an
event the new sizes are sums of old ones (wall plus counter, counter plus counter): a Collatz-like question on a
growing list of numbers. In the run this came close only early: at trips 888 and 3,984 a counter emptied while its
left neighbour held 3 copies (1 would have been a halt). Among the inner counters emptied by a drain step between
trip 2·10^4 and trip 2·10^8, the smallest left neighbour was 50 copies, and after trip 4·10^6 it was 64,974. The
counters grow with the wall (about 10^8 copies at 10^9 trips), so an exact tie gets less likely with every event,
but nothing found here rules it out.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules of the sweeps across the `(10)^n` / `(01)^n` blocks in states C, A and E (`shift_l_C_10`, `shift_r_C_01`, `shift_l_A_01`, `shift_r_E_10`).
- Lean, kernel only (`lean/Drain.lean`, written by `py/drain.py`): the drain step for any number of counters (`drain`), the halting pattern (`halts_two_empty`) and a list of the run's shape that halts (`small_list_halts`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. It halts exactly if two neighbouring counters ever run out together in the way described above;
the drain step is proved, the overflow, merge and rebuild rules are measured, not proved.

## For later

(1) Prove the overflow, merge and rebuild rules in Lean (the same sweep lemmas, plus the zigzag of A and B that
carries the wall back to the left end). (2) With all four rules proved, the machine is a map on lists of numbers;
write it as such and look for what keeps `a(j−1) = 1` away from the moment counter j empties, or for the event
where it fails. (3) `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` is the same kind of binary list, mirrored, and
`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` the base-4 version; one statement of the drain step should cover them.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/lean/check.sh
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/drain.py          # rewrites lean/Drain.lean
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/lists.py check 2e6   # the drain step against the run
gcc -O2 -o list_acc holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/c/list_acc.c && ./list_acc 3e7 1   # the list after 3e7 trips, every other event printed
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
```

## Deep exact run

No halt in the first 5.93x10^18 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 5,931,313,351,842,280,547. It is exact, and at this block size it agrees with the
direct simulator after 2,000,038,489 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/explainer.html`](../../pages/holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/explainer.html)
- [`pages/holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/proof-status.html`](../../pages/holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](../1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B; it is this table started in state E
- [`1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`](../1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/README.md): rename A→D, B→E, C→A, D→F, E→B, F→C; it is this table started in state C

<!-- end of related machines -->

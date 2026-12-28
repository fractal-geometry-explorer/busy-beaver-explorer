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
- **Overflow** (no separator 1 left, no empty counter): the wall becomes a new first counter, the wall starts
  again at 2, and a counter of size 1 is added at the far end: `a0; 0:b1, 0:b2, ..., 0:bk` becomes
  `2; 1:(a0+1), 0:(b1-1), 1:b2, ..., 1:bk, 1:1`.
- **Merge** (an empty counter behind a separator 0, then a separator 1): the empty counter disappears and its two
  neighbours join: `..., 0:q, 0:0, 1:b, ...` becomes `..., 1:(q+b), ...`; the separators 0 in front become 1 and
  the wall gains two, as in a drain step.
- **Rebuild** (an empty counter behind a separator 0, then another separator 0, and a separator 1 somewhere after
  it). The part in front of the empty counter is rebuilt as in an overflow, and the empty counter is refilled from
  its left neighbour: `a0; 0:b1, ..., 0:bm, 0:0, rest` becomes `2; 1:(a0+1), 0:(b1-1), 1:b2, ..., 1:(bm-1), 1:2, rest'`
  (for m = 1: `2; 1:(a0+1), 0:(b1-2), 1:2, rest'`; for m = 0: `2; 1:a0, 0:1, rest'`). In `rest` the drain step
  is done with its first separator left at 0: the later separators 0 become 1, the first separator 1 becomes 0 and
  its counter loses one copy.
- **Merge-overflow** (an empty counter behind a separator 0 and no separator 1 after it): the empty counter and its
  two neighbours join, every separator becomes 1, a counter of size 1 is added at the far end, the wall gains two.

### The whole trip table

These five rules are all that happens. Checks:

- the 403 trips among the first 3·10^7 that are not drain steps were run on the raw machine (`c/list_acc.c`,
  which does that at every such trip); the rules reproduce every one of them: 153 overflows, 126 merges, 123
  rebuilds, 1 merge-overflow (at trip 3,354,788);
- on 60,000 random small lists every rule that applies agrees with one trip of the raw machine
  (`py/table_random.py 2 60000`; the rebuild rule needs bm at least 2 when m is at least 2);
- `c/list_table.c` applies the rules alone. After 10^9 trips its list is identical to that of `c/list_acc.c`
  (27 counters; 201 overflows, 168 merges, 165 rebuilds, 1 merge-overflow), in three seconds instead of ten
  minutes. It then runs 10^11 trips without meeting a list no rule covers: 297 overflows, 257 merges, 254 rebuilds,
  1 merge-overflow, and a list of 33 counters at the end, the largest with 2.3·10^10 copies. After trip 20,000 a
  drain step emptied a counter whose left neighbour held at most 3 copies twice (`list_table 1e11 3`): at trips
  10,253,873,236 (3 copies) and 10,698,939,354 (1 copy). Both times it was the last counter of the list, with
  nothing behind it, so the halting pattern below could not form.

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

### The run far ahead, and other starts (24 December 2026)

`py/far.py` applies the proved trip rules and jumps over the drain steps in closed form (the separators are a binary
number that goes down by one per drain step, so the next event is known), with exact integers. `trip` agrees with the
machine on every one of 34,148 random lists it covers (`random 3 60000`), 0 differ; after 10^9 trips the list is the one of
`c/list_acc.c`; jumps and single trips agree from 272 starts.

- *The machine's own run*: 10^1000 trips, no halt (`run 1000`, 14 minutes; 31,517 overflows, 28,190 refills, 28,195
  closed gaps, 3,316 counters at the end). No trip ever meets two empty counters. The first
  10^500 trips are 6.80·10^999 steps (`run 500`).
- *Steps* (25 December 2026). `far.py` also counts the steps exactly. With wall a0 and P copies in the counters before the
  turn, a drain step takes 6(a0 + P) + 16 steps and an overflow 6(2·a0 + P) + 45; `cost` has the trips that close gaps.
  On the random lists the step counts agree too. From blank tape the machine reaches the start (wall 4, empty list) at
  step 75; the tapes `far.py tapes 60000 200` predicts, before every trip that is not a drain step and at every 200th
  trip, were found on the plain machine at exactly the predicted steps, 623 of 623, up to step 2,314,690,751
  (`c/blank.c`).
- *How close it came.* A halt needs a counter to run out while its left neighbour has exactly one copy left. The closest
  were 3 copies, at trips 889 and 3,985. After trip 10^4 the smallest left neighbour is 50, after 10^9 it is 946 (somewhere
  between 10^200 and 10^250), after 10^250 it is 412,803 (between 10^500 and 10^600), and after 10^600 more than 10^150.
  The sum of 1/size over all counters that ran out, a rough count of the halts to expect, is 0.0012 from trip 10^9 to
  10^1000, and 2.4·10^-6 of it after 10^250. This is an estimate, not a bound.
- *Other starts.* Of the 1,024 starts `4; s:a t:b` with a, b up to 16, followed for 10^12 trips, 100 halt (26 of them
  before trip 400, all reproduced on the machine), 47 reach neighbouring empty counters that `trip` does not
  cover, 863 are still running and 14 do not stop producing events. The last kind is a regular run: from `4; 0:4 0:2` the list
  comes back every 14 trips with 16 more copies in one counter.

So lists of the run's shape can halt and can run forever in a regular way, and an argument for this machine
has to use its own start.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules of the sweeps across the `(10)^n` / `(01)^n` blocks in states C, A and E (`shift_l_C_10`, `shift_r_C_01`, `shift_l_A_01`, `shift_r_E_10`).
- Lean, kernel only (`lean/Drain.lean`, written by `py/drain.py`): the drain step for any number of counters (`drain`), the halting pattern (`halts_two_empty`) and a list of the run's shape that halts (`small_list_halts`). Also the four other trip rules, each for the lists named:
  - `overflow`: from `C> 1 (10)^(a+2) 0 (10)^(b+2) 0 (10)^(b2+2) ... 0 (10)^(bk+2)` on blank tape the head comes back with `C> 1 (10)^2 1 (10)^(a+3) 0 (10)^(b+1) 1 (10)^(b2+2) ... 1 (10)^(bk+2) 1 (10)^1`. Proved for at least one counter, every counter of size at least 2. The trip has two halves: the head runs off the right end, appends `1 10`, comes back turning every separator into 1 (`lpassO`), and at the left end starts again from a short wall `0100`; the second half is a drain step from that wall (`ph2`).
  - `merge`: from `C> 1 (10)^(a+2) 0 (10)^(b1+1) ... 0 (10)^(bk+1) 0 (10)^(d+2) 0 1 (10)^(c+1) R` (an empty counter between `(10)^(d+2)` and `(10)^(c+1)`) the head comes back with `C> 1 (10)^(a+4) 1 (10)^(b1+1) ... 1 (10)^(bk+1) 1 (10)^(d+c+3) R`. The turn closes the gap (`turnM`); the rest is the way back of a drain step.
  - `merge_overflow` (24 December 2026): from `C> 1 (10)^(a+2) 0 (10)^(b1+1) ... 0 (10)^(bk+1) 0 (10)^(d+2) 0 0 (10)^(c+2) 0 (10)^(c2+2) ... 0 (10)^(cj+2)` on blank tape (an empty counter between `(10)^(d+2)` and `(10)^(c+2)`, no separator 1 anywhere) the head comes back with `C> 1 (10)^(a+4) 1 (10)^(b1+1) ... 1 (10)^(bk+1) 1 (10)^(d+c+4) 1 (10)^(c2+2) ... 1 (10)^(cj+2) 1 (10)^1`. Going out the head marks the gap with `11` (`g0`) and runs off the right end as in an overflow; coming back it closes the gap (`gA`) and the rest is the way back of a drain step. Proved for both neighbours of the empty counter, and every counter after it, of size at least 2.
  - rebuild (24 December 2026), in two theorems for the first half and one for the second. `rebuild_far` and `rebuild_near`: from `C> 1 (10)^(a+2) 0 (10)^(b1+2) ... 0 (10)^(bk+2) 0 (10)^(d+3) 0 0 (10)^(c+1) [0 (10)^(c1+1) ... 0 (10)^(e+1)] 1 (10)^(x+1) R` (an empty counter between `(10)^(d+3)` and `(10)^(c+1)`; `far` has at least one more counter behind a separator 0 before the separator 1, `near` has none) the head reaches the left end with the short wall, `C> 0100 (10)^(a+3) 1 (10)^(b1+2) ... 1 (10)^(bk+2) 1 (10)^(d+2) 1 (10)^2 0 (10)^(c+1) [1 (10)^(c1+1) ... 1 (10)^(e+1)] 0 (10)^x R`. `short_wall`: from `C> 0100 (10)^(a+3) 1 (10)^(b+2) Y` the head comes back with `C> 1 (10)^2 1 (10)^(a+3) 0 (10)^(b+1) Y`. Together they are the rebuild rule of the table, for an empty counter that has at least one counter in front of it, its left neighbour of size at least 3 and the other counters in front of size at least 2. On the way back the head bounces once at the gap and takes two copies from the left neighbour (`gB`, `gD`); the rest is the way back of an overflow.
  - the same rules without most of the size conditions (24 December 2026, section "The four rules for counters of any size"). The way back from the right end is proved for counters of any size (`lpassL`, on `crossOne`), and so is the turn there (`right_end`). `overflow_any`: any list, also the empty one and counters of one copy, up to the short wall; `short_wall_any` is the rest of the trip. Rebuild: the drain step in the part after the gap is a hypothesis `RestStep`, proved by `rest_near` and `rest_far`; with it `rebuild_wall` (the empty counter directly behind the wall: the wall gives it two copies), `rebuild_big` (left neighbour of at least 3 copies, any counters in front) and `rebuild_two` (left neighbour of 2 copies) reach the short wall. `merge_overflow_any`: counters of any size after the gap, left neighbour of at least 2 copies.
  - the wall or a counter of one copy next to the empty counter (24 December 2026, last section of the file). `merge_wall` and `merge_overflow_wall`: the empty counter directly behind the wall; the wall takes the counter after it and gains two, `C> 1 (10)^(a+2) 0 1 (10)^(c+1) R` becomes `C> 1 (10)^(a+c+5) R`. `merge_one`, `merge_one_wall`, `merge_overflow_one`, `merge_overflow_one_wall`: the left neighbour of the empty counter has one copy (with a counter of at least two copies, or the wall, in front of it); the rule of the table holds unchanged, the head closes the gap across the whole neighbour (`tm1`, `gA1`). `rebuild_one` and `rebuild_one_wall`: a rebuild whose left neighbour has one copy. Here the table's rule does not apply and the machine does something else (`gB1`): the neighbour is refilled to two copies behind a separator 1, the copy comes from the counter before it (at least three copies) or from the wall, and an empty counter behind a separator 0 is left in front of the part after the gap, whose first counter gains a copy and a separator 1: `..., 0:(e+3), 0:1, 0:0, 0:(c+1), rest` reaches the short wall with `..., 1:(e+2), 1:2, 0:0, 1:(c+2), rest'`. The next trip that gets there is a merge.
  - any run of one-copy counters next to the empty counter (24 December 2026, last section of the file). The head crosses a counter of one copy in three steps on the way back (`cro`), so any number of them is treated at once: `merge_ones`, `merge_overflow_ones` and their versions at the wall, and `rebuild_ones` (at least three copies in the counter before the run), `rebuild_ones_two` (two copies) and `rebuild_ones_wall`. The one-copy counters stay, now behind separators 1; the one next to the gap plays the part it has in `merge_one` and `rebuild_one`: `..., 0:(e+3), (0:1)^(n+1), 0:0, 0:(c+1), rest` reaches the short wall with `..., 1:(e+2), 1:2, 0:0, (1:1)^n, 1:(c+2), rest'`. With these, every merge, merge-overflow and rebuild with one empty counter is proved, whatever stands left of it.
  - any number of empty counters on one trip (24 December 2026, section "Any number of empty counters"). Going out the head only marks the empty counters. Coming back it treats them from the far one to the near one: if it arrives on a 1 (after a turn at a separator 1) the empty counter is refilled from its left neighbour, if it arrives on `0 0` (after the right end) it is closed and its neighbours join; and each of the two sends the head on in the other way. So they are refilled and closed alternately. `R1` and `R0` are the two ways, `far_refill`, `far_close`, `far_merge`, `next_refill`, `next_close`, `next_merge` pass them on, `trip_refill` and `trip_close` are the whole trips. Two empty counters next to each other behind separators 0, with a third separator 0 and a counter after them, are the halting pattern.
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. It halts exactly if two neighbouring counters ever run out together in the way described above;
all five trip rules are now proved in Lean, for counters of any size and also with the wall or a counter of one
copy next to the empty counter, and for any number of empty counters on one trip.

## The wall-counter word map (27 December 2026)

This table is the table of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` with the states renamed (A B C D E F of that table are E F A B C D here), started in that table's state C. The word
map of that machine's `lean/Visit.lean` (every visit as a rule on wall words) therefore applies here; its
`lean/Kin.lean` (kernel) proves `never_halts_C_of_wIter`: **this machine never halts if the map can be applied for ever from the word
reached at step 26.** The first 300 visits are checked by `decide`, and its `py/word_twin.py` follows the map 200,000
visits from here, always defined.

## For later

(1) The theorems for several empty counters on one trip ask for at least three copies (refill) or two (close) in the
left neighbour of each; one-copy counters between two empty ones are not covered, and `py/far.py` stops there. (2) The machine is now a map on lists of numbers (`c/list_table.c`, five rules, 10^11 trips); with the rules
proved it would be exact. Look for what keeps `a(j−1) = 1` away from the moment counter j empties, or for the event
where it fails. (3) `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` is the same kind of binary list, mirrored, and
`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` the base-4 version; one statement of the drain step should cover them.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/lean/check.sh
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/drain.py          # rewrites lean/Drain.lean
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/lists.py check 2e6   # the drain step against the run
gcc -O2 -o list_acc holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/c/list_acc.c && ./list_acc 3e7 1   # the list after 3e7 trips, every other event printed
./list_acc 3e7 1 | python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/table_check.py   # the rules against those raw trips
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/table_random.py 2 60000   # the rules on random small lists
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/far.py random 3 60000   # the trip rules against the machine
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/far.py run 1000         # the own run to 10^1000 trips, 14 minutes
gcc -O2 -o blank holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/c/blank.c
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/far.py tapes 60000 200 | ./blank 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC C 3000000000   # its tapes and steps against the plain machine
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/far.py starts 16 12     # other starts
gcc -O2 -o list_table holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/c/list_table.c && ./list_table 1e11 3   # the rules alone, about ten minutes
python3 holdouts/1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
```

## Deep exact run

No halt in the first 5.93x10^18 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 5,931,313,351,842,280,547. It is exact, and at this block size it agrees with the
direct simulator after 2,000,038,489 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Halting is an explicit map coming to a stop (27 December 2026)

`halts_iff_C` (`lean/Total.lean` of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`, kernel only): **this machine halts from blank tape if and only if the map
`vstep` on wall words, iterated from `(0, [0]1 [1]1)` (step 26), stops at some visit.** The map covers every word that occurs, in both directions; it stops
only where the head meets exactly four 0s and then a 1. Its table is in that machine's README.

## No halt in 10^20000 steps, in Lean (28 December 2026)

The word map of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` now has a fast program, proved right for every start word: all plain counting visits between two events are one
move (its `lean/Count.lean`, `far_ok`). For this machine, with the states renamed:

- `no_halt_kernel_C` (`lean/Far.lean` there, kernel only): no halt in the first 10^20 steps, 1,513 moves.
- `no_halt_long_C` (`lean/FarLongC.lean` there, `native_decide`, about seven minutes with `check_far_long.sh FarLongC.lean`): **no halt in the first 10^20000 steps**,
  1,774,725 moves of a run that keeps the walls in a tree and lets the carries wait (`lean/WallTree.lean` there; before: 10^2000 steps). This goes past the run of `py/far.py` (6.80·10^999 steps, trusted), which stays as a second program.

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

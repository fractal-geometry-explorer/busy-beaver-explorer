# 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---

bbchallenge id 4608. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1RC | 1RF |
| C | 1RD | 0RA |
| D | 1LE | 0RC |
| E | 1LC | 0LD |
| F | 0RD | --- |

## What it does

**One way of writing the tape.** This table is the cursor core of
[`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md) with state E
going left on 0: it is the table of [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/README.md), renamed (A->D, B->E, C->C, D->A, E->B, F->F), mirrored,
and started in that machine's state D. Everything below is written in that frame, so the tape is read from this
machine's right end: `(01)^n` there is `(10)^n` here. The first run is the "fuse" b^k of the older description, and the
pile `a^n` of blocks `1101010` is the tail of units `| 1`.

### The list and its cursors

At a round start (core state A at the left end) the tape is a list of runs `n = (01)^n` between separators
`| = 00110`, with a few *cursors*, single cells in quotes that do not fit the pattern:

    m | x1 | x2 | ... | xk | 1 "1" r | y1 | y2 | ...

A round costs the first run m one pair. If there is a cursor, the round moves the first cursor and changes nothing
else. If there is none, the head runs to the end of the tape and appends one unit `| 1`. That is the plain counting
phase, n -> n+1, k -> k-1.

### One reorganisation as a map

When the first run is used up, its separator turns into a new cursor. A cursor enters a run of length n in one of two
modes, `| 1 "1" n-1` (A) or `| 1 "110" n` (B), and the run it leaves behind depends only on n and the mode:

| mode | n | new run | next run entered in | rounds spent |
|---|---|---|---|---|
| A | odd | 3n | B | n+1 |
| A | even | 3n+4 | A | n+2 |
| B | even | 3n+4 | B | n+2 |
| B | odd | 3n+8 | A | n+3 |

A new cursor first eats the run x at the front and then has a budget of **2x+2** rounds (x even, next run in mode B) or
**2x+5** (x odd, mode A). It crosses runs while the budget lasts and stops inside the run it cannot pay for. The next
new cursor eats the front run again, so the numbers are tripled over and over from the left, up to the place where the
new cursor meets an old one. A collision removes or merges cursors; when none is left, counting starts again. **So the
new k is not a function of the old k alone**: it is the budget left over when the last cursor vanishes, and that depends
on the whole list. This is why a fit of new k against (n, S, k) could not work, and the table above replaces it.

Example (round 23,593, step 6.48e8): the tape is `4012 | 286 | 539 | 915 | ...`. After 4,012 rounds of counting the new
cursor eats 286 and has 574 rounds. Crossing 539 in mode B costs 542 and leaves 1625, and the cursor stops inside 915.
The next front run is 1625.

The repeated pairs of the old description are this table at work: the tail `1 | 1` becomes `3 | 11`, then `9 | 41` or
`17 | 33`, and so on.

### How far this goes

`py/births.py` applies the table to whole periodic stretches of the list at once, so a reorganisation costs a few hundred
operations however large its numbers are. **No halt in 24,671 births, 3,734 counting phases, more than 10^1287 rounds
and more than 10^2573 steps** (500 seconds; the step count is a lower bound, 4 steps per pair crossed). Before, the record
was 1.35e11 steps. Computed, not proved: births, collisions and short runs are run round by round on the tape near the
cursor, and when the head passes a long periodic stretch in such a round, the result is extended from 5, 6 and 7
copies. Checks: the same tape as the round-by-round simulator after each of 358 operations (to step 29,658,161; all 12
machines below pass it), and as the December simulator `skip6.py` at 10 tapes without a cursor up to step 55,005,041,791.

On the way `1111` stood at 52 round starts, always a `"1110"` that walked on. The words seen directly before a
separator were `"1"`, `"0"`, `"10"`, `"00"` and `"11"`. Every known way to halt needs a `"110"` or `"1110"` there.

### Almost the same run as its sibling

The run of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` (the same table, started in state A) has the same list outside the tail through the first 102 births, up
to about round 1.4e13: at every birth in that stretch both eat the same run. The number of units `| 1` at the far end
differs by a few. At birth 103 (round 14,113,759,038,498 here and 14,113,759,038,502 there) the runs part. So the two are
separate questions, although a comparison of the front of the list below 10^13 rounds could not tell them apart
(`py/births.py shadow`).

## Halting

F on a 1 only; F from B on a 1, B (with a 1 ahead) from A on a 0, A only from C on a 1: it halts iff `C> 1 0 1 1` occurs.
In the core's frame: exactly when `1101 (001)^j` stands left of the head in state A reading 1 (`bad_halts`,
`bad_halts_succ`). Halting tapes of this list form exist (`collide_halts`).

## Status

Open.

- **Lean, kernel** (`lean/Crossing.lean`): `cross_run` (the table, for every n, any runs of at least 2 behind the cursor
  and any tape behind the next separator), `cross_list` (any number of runs, by induction), `end_rounds` (counting),
  `birth_sep`, `first_even`, `first_odd` (birth and budget), and `reorganisation`, which joins them: from any tape
  without a cursor to the last run the new cursor can pay for. `halts_iff_first`: this machine halts from blank tape
  exactly when the core halts from the list `1 "11"`. Collisions are not in it, except those in `lean/Core.lean`. The crossing theorems are
  stated for a budget that leaves the first run at least one pair.
- **Lean, kernel** (`lean/Core.lean`, `lean/CoreSeps.lean`, ported by `py/port_core.py`): the core's rules.
- **Lean, kernel** (`lean/Rules.lean`, from `py/rules.py`): `c_run`, `d_run`, `d_back`, `e_back`, `d_blocks`,
  `d_blocks_back`, `f_blocks`; `halt_shape` (`C> 1 0 1 1` reaches F on a 1 in 3 steps), `halt_after_shape`.
  `lean/Blank.lean`: no halt in 10^7 steps.
- **Computed**: no halt in more than 10^2573 steps (`py/births.py`); near misses in 10^9 steps (`c/nbhd.c`): A read a 0
  5,815,845 times, followed by `1 0 1` 5,815,812 times, `1 0 0` 16, blank 17, never by `1 1`.

## Notes for later

- What is left is the collisions. Every halt known for this table comes from a cursor that meets an old one with short
  runs around it. A finished table of those meetings, by the words of both cursors, the
  parity of the gap and what follows, would turn the machine into a map on lists with no simulation in it.
- The table may not be finite. Counting the short stretches of tape on which a round is run explicitly (runs of 8 or
  more kept only by parity), 1,092 different ones occur in the first 1,600 births, 1,328 in 3,200 and 1,595 in 6,400:
  still about 250 new ones per doubling.
- That map alone will not prove the machine runs forever: whether a cursor stops just before a separator depends on the
  sizes of the budgets, not on their residues.

## Reproduce

```sh
gcc -O2 -o samples holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/c/samples.c && ./samples 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD--- 1000000000 C L 997000000 2
gcc -O2 -o nbhd holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/c/nbhd.c && ./nbhd 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD--- 1000000000 A 0
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/rules.py > holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/Rules.lean
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py run 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD--- 500
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py check all        # about a minute for the 12 machines
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py check6
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py regimes; python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py shadow
```

## Pages

- [`pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/explainer.html`](../../pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/explainer.html)
- [`pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/proof-status.html`](../../pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/README.md): rename A→D, B→E, C→C, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C
- [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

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

## Where a halt could come from: random lists (25 December 2026)

**Short answer.** A halt needs a coincidence of small numbers, and the numbers of the run only grow. This makes a halt
very unlikely, but it is an estimate, not a proof.

`c/births.cpp` does the operations of `py/births.py` in C++ (the same tape, block for block, at seven checkpoints up to
2,500 births on all 12 machines; `py/births_cpp_check.py`). It has two uses.

**The real runs, 8 minutes each.** None halted, and no `"110"` or `"1110"` ever stood directly before a separator
(472,819 births together):

| machine | births | rounds, more than |
|---|---|---|
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | 36,134 | 10^4136 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | 59,568 | 10^3757 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` | 53,238 | 10^3830 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | 52,397 | 10^3745 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | 28,255 | 10^3894 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` | 33,786 | 10^3907 |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | 54,354 | 10^3888 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` | 31,277 | 10^3935 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` | 28,256 | 10^3851 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | 33,291 | 10^3922 |
| `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` | 29,952 | 10^3865 |
| `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` | 32,311 | 10^3780 |

**Random lists.** Start from `m | x1 | ... | xk | 1 | 1 | ...` with random numbers, 2 to 7 of them at the front, and a
tail of up to 2^60 units. A cursor stops directly before a separator all the time, at a steady rate per birth, also in
the real runs, because every counting phase lays a new tail of ones. What it leaves there is almost always `"0"`, `"1"`,
`"10"`, `"00"` or `"11"`, from which no halt is known. `"110"` before a separator, the first stage of every known halt:

| front numbers up to | births, all three tables | `"110"` before a separator |
|---|---|---|
| 2^4 | 1,330,800 | 49 |
| 2^6 | 1,362,000 | 77 |
| 2^8 | 1,374,600 | 6 |
| 2^10 | 1,321,800 | 4 |
| 2^12 | 1,665,600 | 0 |
| 2^14 | 1,569,600 | 1 |
| 2^16 | 1,540,200 | 0 |
| 2^20 | 1,484,400 | 0 |
| 2^60 | 18,044,000 | 0 |

`"1110"` before a separator, the last stage, never came up, and none of these lists halted; nor did any in another 13.6
million births from fronts up to 2^4 and 2^6. So no clean list that halts is known: the halting tapes of `collide_halts`
have a cursor put in by hand.

The small numbers of the tail were harmless in all of this. One guess at the reason: they start as ones, and crossing an
odd run leaves an odd run, so they are not arbitrary small numbers. The danger is in the front, where a cursor has to stop a few pairs from another one, with a chance that falls as the
numbers grow.

## Halting odds: near misses are linked, and they thin out (26 December 2026)

**Short answer.** For each of the 12 machines on these tables the chance of ever halting is estimated at **about 10^-8 or less**.
This is a heuristic: it uses measured rates, a power law that is extrapolated, and the assumption that two rare events are
independent.

**What the known way to halt costs.** It needs two exact stops (`lean/StallHalt.lean` in the sibling folders). First a cursor has to
stop for good as `| 1 "110" |`, directly before a separator. Later another cursor has to arrive at an odd distance and run out of
budget in exactly one given round. `c/births.cpp plant` puts the first stop into a list by hand and lets the list run:

| numbers in the list, 2^B to 2^(B+1): B = | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| lists | 10,000 | 10,000 | 10,000 | 10,000 | 20,000 | 20,000 | 30,000 | 30,000 |
| `"1110"` before a separator at some time | 5,074 | 4,928 | 5,054 | 4,934 | 9,925 | 10,109 | 15,092 | 14,985 |
| halt (E on 0 = 1LC) | 82 | 60 | 21 | 9 | 15 | 11 | 2 | 2 |

So clean lists with one cursor word put in do halt, and the second stop costs about 0.07 divided by the size of the numbers. With
E on 0 = 1RB the counts up to B = 8 are the same. With 1RD no list of this kind halted, but lists with a wider spread of sizes did in an earlier version of the count (23 of 8,000 for
numbers up to 2^4).

**A trap.** In the real runs the run that a new cursor eats is nearly always within a factor 2^20 of the number of all rounds so far, and
that number is beyond 10^3700. If the numbers were unrelated, the odds would be about 10^-3700. They are not unrelated: they come
from one another by tripling and adding 4 or 8, so a budget can end a few pairs from a separator although both numbers have
25 digits. `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` does this at birth 187, near round 2^82: a cursor stops 2 pairs before the end of
its run, and a few births later a front run of only 106 pairs stands between numbers near 10^24.

**How often.** A near miss is a birth that leaves the old cursor fewer than 64 pairs before the end of a run of 2^30 pairs or more.
`c/births.cpp hazard` lets small random lists run on and counts them (all three tables together from 2^100 on, 1LC below):

| round number | cursors left in huge runs | near misses | rate times log2(round) |
|---|---|---|---|
| 2^33 to 2^55 | 546,041 | 213 | 0.017 |
| 2^55 to 2^77 | 770,150 | 48 | 0.004 |
| 2^77 to 2^110 | 1,062,663 | 46 | 0.004 |
| 2^100 to 2^300 | 473,536 | 12 | 0.005 |
| 2^300 to 2^1000 | 1,679,765 | 9 | 0.003 |

If the numbers were unrelated, the rate would be 2^-24 or less from the start. It falls only like 1/log2(round), about 0.004/L at round 2^L. The
12 real runs (55 seconds each, 250,000 births together, up to about 2^7600) had two near misses, both early: at round 2^82, and
at round 2^48 in `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`. No `"110"` stood before a separator after round 2^30 in about 6 million births of random lists.

**The estimate.** The real runs have about 3 births per doubling of the round number. A halt needs two such exact stops; if they are
independent, the hazard per birth is at most (0.004/L)^2. Summed over all births after the runs made so far (L about 12,400) that is
about 4*10^-9. Two things make the true value smaller: the first stop needs the word `"110"` as well, and the second needs one exact
round where the count allows 64. One thing could make it larger: near misses come in clusters, so two of them may not be independent.
The sum converges, but slowly, like 1/L. A longer run therefore helps little.

```sh
cd holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/c && g++ -O2 -std=c++17 -o births64 births.cpp
./births64 plant 1LC 9 10000 5            # seconds
./births64 hazard 1LC 52 540 4 110        # 9 minutes; for 2^1000 build with -DBIG and use: hazard 1RB 51 540 4 1000
./births run 1RB C 15 100000 log          # built with -DBIG as below; prints the near miss at birth 187
```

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
- Open: a list without a cursor that halts, or a proof that there is none. `c/births.cpp random` finds none.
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
g++ -O2 -std=c++17 -DBIG -o births holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/c/births.cpp -lgmpxx -lgmp && ./births run 1LC D 480   # needs libgmp-dev
g++ -O2 -std=c++17 -o births64 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/c/births.cpp && ./births64 random 1LC 5 40 12 6
python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births_cpp_check.py ./births
```

## Pages

- [`pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/explainer.html`](../../pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/explainer.html)
- [`pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/proof-status.html`](../../pages/holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/check.sh
```

## No halt in the first 10^1000 steps, in Lean (27 December 2026)

`Runs t7 1000` in `lean/FarRun3.lean`, and the same for the eleven other machines of the cursor core (`far_1` to `far_12`):
each makes 10^1000 steps from blank tape without halting. Before this the proved bounds were 10^7 to 10^12 steps. It decides none of
the twelve.

- **The program is proved** (kernel): `lean/Cursor.lean` has the rules of the core with the entry in which the three tables differ
  (E reading 0) left open; `lean/Tokens.lean` writes a tape as a list of cells, runs and repeated patterns of runs;
  `lean/FarOps.lean` follows one round cell by cell, but passes old numbers and old cursors in one move, for any tape;
  `lean/FarMoves.lean` has the long moves: all rounds without a cursor at once (`pure_ok`), a cursor that crosses many copies of a
  pattern of numbers (`cross_ok`), a cursor that walks inside a number (`walks_ok`). `next_ok` says that a move of the program is a
  run of the machine. Meetings of cursors need no list of cases: they are followed cell by cell.
- **The runs are compiled code** (`native_decide`), 70 to 90 seconds for each machine. A run stops when the first number of the list
  has 1001 digits. After n steps no cell beyond the distance n is written (`blank_beyond`), so writing that number took more
  than 2·10^1000 - 1 steps (`far`).
- `lean/Twelve.lean` has the twelve tables and the renamings, written by `py/twelve.py`.

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/check_far.sh     # about 16 minutes; "check_far.sh 1" to "4" for a quarter each
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/README.md): rename A→D, B→E, C→C, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C
- [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

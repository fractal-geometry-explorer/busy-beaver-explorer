# 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---

bbchallenge id 105641. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Analysed by hand from the generated folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 0RD |
| C | 1LB | 1LF |
| D | 0LA | 0RE |
| E | 1RD | 0RA |
| F | 1LD | --- |

## What it does

**A period-3 background.** After a sweep to the right the tape repeats `100`; a sweep to the left turns each
`100` into `110` (`001` into `101`, `010` into `011`). The leftward sweeps are shift rules, proved in
`lean/Rules.lean`.

**Walls and groups.** The phase of the repetition slips at walls `000`. The right end at step 1,925,758,219
(width 50,930):

```
(100)^117 (010)^115 (001)^115 000 (100)^127 (010)^111 (001)^111 000 (100)^111 (010)^111 (001)^111 000
  ... 000 (100)^7 (010)^7 (001)^7 000 (100)^7 (010)^5 (001)^3 000 (100)^5 (010)^5 (001)^5 000
  (100)^7 (0100100100)^4 1 (0010)^3 0
```

There are 96 groups `(100)^a (010)^b (001)^c` with a ≈ b ≈ c, and the group sizes form a staircase falling from
about 115 to about 5, by about 2 per group with plateaus. Earlier the steps were larger (domain lengths 206, 194,
182, 170, ... at step 2.2·10^8).

## Halting

The only halting transition is F1, reached as `1 C>1` (C reads 1, moves left onto a 1). The sweeps never produce it
inside a domain; it would have to arise at a wall. There is no rule yet for how the walls move.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (from `py/rules.py`, kernel): the three leftward shift rules `a_left`, `b_left`, `c_left`.
- Computed (`tools/c/triage.c`): no halt in 10^9 steps.

Everything else on this page is heuristic: read off runs of up to 2·10^9 steps (`tools/c/tokrun.c`), not proved.

## For later

- Find the rule of a single sweep at a wall (what `000` between two domains becomes, and how far it moves), then the
  rule for a group of three domains; that would turn the staircase into a counter with an explicit carry.

## Reproduce

```sh
python3 holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/py/rules.py | diff - holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/lean/Rules.lean   # the rules file is current
gcc -O2 -o tokrun tools/c/tokrun.c
./tokrun 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- 400000000 x=0 LR 2000 | tail -4   # the tape each time the head extends it (x is a 0)
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.90x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 4 checkpoints, the last at 1.00x10^9 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 75 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- 400
```

## Monotone-list screen (5 December 2026)

Observed, not proved ([`../recent-proofs/followup/monotone-list.md`](../recent-proofs/followup/monotone-list.md)). A cycle of the shared table, as seen on 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC (sides mirrored here if this start is mirrored): the last list entry is eaten into a unary
counter at the left end, then one round trip per entry carries each complemented entry across the boundary, where it
comes back 2 longer, paying 1 from the counter per turn; the tape is extended at the far end and the next cycle starts.
A halt needs state A reading 1 with `1 1` on the two cells ahead of it (left of the head), so a `111` ahead of
the head that starts under it in a state other than B; in 10^9 steps state A never has `11` ahead and no `111` is ever left of the head (except
under the head in state B). An order on the list does not come for free: entries are eaten and created at the ends.
A learned closed language with run counters and a backward k-induction from the window language left of the head
(`tools/monolist/`) do not close.

## Halts-iff through the shared table (23 December 2026)

This machine is the table of [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) with the states renamed and mirrored; its run from blank tape is that
table's run from state C. `holdouts/1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/lean/Siblings.lean` proves, with no hypothesis, that it halts from blank
tape if and only if the accelerated run of `Engine.lean` there (the run-length simulator with the proved conveyor
jump), started on the empty tape in state C, stops (axioms propext, Quot.sound). This does not decide the machine.

## Collision table and halting windows (24 December 2026)

The run is cut into *travel* (a one-cycle shift rule `s> w → w' s>` or its mirror applies, for a word of at most
12 cells) and *collisions* (the steps between two travels). `[A]` is the head in state A, standing on the cell after
the bracket. `tools/defectgas/gencol.cpp` writes `collisions.txt`.

Census of 100,000,000,249 steps from blank tape: 99.894% of the steps are travel, 105,808,337 collisions of 19 kinds. Kinds seen by step: 15 by 1e3, 16 by 1e4, 17 by 1e5, 17 by 1e6, 18 by 1e7, 18 by 1e8, 19 by 1e9, 19 by 1e10, 19 by 1e11.

| shift rule | steps a copy | copies crossed |
|---|---|---|
| `010 <B` → `<B 101` | 3 | 16,433,105,277 |
| `A> 011011` → `100100 A>` | 6 | 8,268,084,563 |
| `001 <A` → `<A 110` | 3 | 92,913,922 |
| `A> 0111` → `1000 A>` | 4 | 52,757,122 |
| `0100110 <B` → `<B 1001101` | 7 | 52,618,778 |
| `B> 110110` → `001001 B>` | 6 | 21,112,109 |
| `D> 10` → `01 D>` | 2 | 241,208 |
| `0011 <A` → `<A 0110` | 4 | 99,229 |
| `0100 <D` → `<D 1101` | 6 | 25,677 |
| `0100010010 <D` → `<D 1101101101` | 24 | 12,414 |
| `0110010 <D` → `<D 1101100` | 7 | 1,438 |
| `01001000110 <B` → `<B 10011011101` | 13 | 466 |
| `A> 01101011` → `10010100 A>` | 8 | 321 |
| `0101010 <D` → `<D 1101100` | 21 | 13 |
| `0110010010 <D` → `<D 1101101100` | 10 | 12 |

| collision | arrives moving | leaves moving | times | first at step |
|---|---|---|---|---|
| `[A]00` → `1[B]0` | right | left | 52,660,136 | 71 |
| `0[B]0` → `[A]01` | left | right | 52,619,961 | 300 |
| `[A]011` → `10[D]1` | right | right | 239,587 | 121 |
| `1[D]0` → `[A]10` | right | left | 238,196 | 125 |
| `0[B]0` → `[A]01` (tape end) | left | right | 41,236 | 43 |
| `1[D]0` → `[A]10` | left | left | 4,637 | 58 |
| `[A]010` → `10[D]0` (tape end) | right | left | 1,687 | 50 |
| `[A]011` → `10[D]1` | left | right | 1,459 | 21 |
| `10[A]1` → `[B]110` | left | right | 908 | 286 |
| `[A]010` → `10[D]0` | right | left | 131 | 5,189 |
| `1[D]0` → `[A]10` (tape end) | right | left | 127 | 17 |
| `[A]00` → `1[B]0` (tape end) | right | left | 110 | 209 |
| `[A]011` → `10[D]1` (tape end) | right | right | 95 | 13,298 |
| `[A]00` → `1[B]0` | left | left | 41 | 1,333,569 |
| `101[D]0` → `0[D]100` (tape end) | right | right | 20 | 11 |
| `10[A]1` → `[B]110` (tape end) | left | right | 3 | 29 |
| `[A]00` → `1[B]0` (tape end) | start | left | 1 | 0 |
| `0[B]01` → `10[D]1` (tape end) | left | right | 1 | 4 |
| `[B]1111` → `000[A]1` | right | left | 1 | 351,590,884 |

Exit analysis: 277 possible collisions, 11 halting windows, 0 unresolved cases.

Halting windows: `11[A]00` (4 steps), `1[A]010` (7 steps), `11[A]1` (2 steps), `10[B]00` (8 steps), `111[B]0` (3 steps), `11[B]10` (6 steps), `1[C]1` (1 steps), `110[D]0` (5 steps), `111[D]0` (3 steps), `11[E]00` (4 steps), `[F]1` (0 steps).

The halting windows come from `tools/defectgas/coltree.py`: from each state with a shift rule and every cell unknown, the
run is split whenever an unknown cell is read. Every case ends in a collision or a halt, so the machine halts if and
only if, right after a shift step, the cells around the head match a halting window. Lean (`lean/Collisions.lean`,
generated by `tools/defectgas/gencollean.py`): the shift rules for any number of copies (`sh_*`), the collisions (`col_*`),
the halting windows (`halt_*`) and `halts_iff_window` (halts iff the run reaches the configuration one step before
the halt: state C reads 1 with a 1 on its left).

**Not decided.** With never-visited cells kept apart (`tools/defectgas/cpsmark.py`), halting configurations stay reachable in
the middle of the tape, so the edge argument that works for 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA does not apply here.

## Pages

- [`pages/holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/explainer.html`](../../pages/holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/explainer.html)
- [`pages/holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/proof-status.html`](../../pages/holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/lean/check.sh
```

## Rounds jumped (24 December 2026)

This is the table of [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) started in state C, in a mirror. With the rule proved there for one unit of the counter
(`lean/Round.lean`), `c/round_sim.cpp` in that folder runs this machine to 1.00·10^15 steps (20,413,426 rounds) without a halt.
Exact simulation, not proved in Lean.

Inside Lean (`lean/RoundRun.lean` and `lean/Siblings.lean` there): this machine halts if and only if the run with rounds
jumped stops (`H29687SibC.halts_iff_stops`), and compiled evaluation finds no halt in the first 10^9 steps (`no_halt_C`).
With the rule for a whole cycle, also proved there (`cycle_rule`, `lean/Queue.lean`), it finds none in the first 10^30 steps (`far30_C`, `lean/QueueFarC.lean`, 28 December 2026).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](../1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md): rename A→C, B→D, C→E, D→B, E→F, F→A and exchange left and right; it is this table started in state F, in a mirror
- [`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`](../1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/README.md): rename A→B, B→A, C→D, D→C, E→F, F→E and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

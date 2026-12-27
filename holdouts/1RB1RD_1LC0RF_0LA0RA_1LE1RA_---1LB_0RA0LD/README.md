# 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD

bbchallenge id 175040. Halting from blank tape is open. Decoded on 25 December 2026: mirrored, it is the wall counter of `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | 0RF |
| C | 0LA | 0RA |
| D | 1LE | 1RA |
| E | --- | 1LB |
| F | 0RA | 0LD |

## What it does

With `p = 0111110` and `q = 011111110`, at step 5,607,797,795 (head in A at the right end):

    p 0 1^9 0^2 1^9 0^2 1^9 0 p^7782 0 1^3 0 p^3734 0 1^3 0 p^4744 0 1^9 0 p^2189 0 1^9 0 p^27 0 1^9 0 p^1381 0 1^9 0 p^993 0 1^9 0 p^150 0^2 A>

Long blocks of `p` separated by `0 1^9 0`, `0 1^3 0` or `q`. Earlier lists: 2230, 116, 160, 1051, 174 at step
1.59·10^8; 8011, 3169, 12, 311, 1467, 15, 1007, 156 at 2.82·10^9. The sweeps rewrite the tape seven cells at a time
(the Lean rules). The width grows like 2·sqrt(t) (72,388 at step 1.36·10^9, 147,106 at 5.61·10^9).

## Decode (25 December 2026): the wall map of the same-table machine

Mirrored and renamed (A→B, B→C, C→A) this is the table of [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](../1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md), started in its state C.
The separators above are that machine's ten walls, and its proved map applies as it stands: one round trip advances
every wall the head reaches by one digit, a carry out of the top adds a wall, and walls merge. The blocks change
irregularly because the walls are digits of a counter.

- **Check against the run.** The model gives the exact step and tape at all 22,056 visits to the growing end from step
  2,191 to 399,962,649; 21,117 of the round trips (95.7%) are steps of the proved map, the rest births and merges.
- **What it cannot do.** Some wall lists halt (Lean: `birth_crowd_halts`, `crowd_halts`), so the map plus "any walls"
  is not an invariant. See "Crowded walls" in the other machine's README.
- **The real run.** At its 28 births up to 1.4·10^10 steps, four neighbouring walls are never closer than 104 blocks.
  Halting lists of four walls found so far have gaps adding up to 10 blocks or fewer.

## What is proved

- Lean, kernel (`holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/lean/Sibling.lean`, namespace `H175040`): `pass_spec` (one round trip is one step of the
  wall map, for every wall list), `reach_total` (181,367 steps from blank tape, the last 99,696 by 99 steps of the
  map), `halts_iff` (this machine halts from blank tape iff the other table halts from that record).

- Lean, kernel (`lean/Rules.lean`, from `py/rules.py`): the sweep rules

    L A> (0101111)^n R -> L (1001111)^n A> R
    L D> (1010111)^n R -> L (1100111)^n D> R
    L D> (1110101)^n R -> L (1111001)^n D> R
    L F> (0111101)^n R -> L (0111110)^n F> R
    L B> (1011110)^n R -> L (0011111)^n B> R
    L A> (1101011)^n R -> L (1110011)^n A> R
    L A> (1111010)^n R -> L (1111100)^n A> R
    L A> (0011111)^n R -> L (0111111)^n A> R

- Lean (`lean/Blank.lean`, generated): the halting configurations, no halt in 10^4 / 10^7 steps.

Everything under "What it does" is observation from simulation, not proof.

## A run by jumps to 10^100 visits (25 December 2026)

`py/jumprun.py` of [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](../1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md) jumps from one merge or birth to the next. It reached 10^100 visits to the
growing end, at least 2.7·10^199 steps, without a halt (tested against the direct run, not proved). Four walls were never
closer than 81 blocks at a birth, 78,934 after the 100th. The gaps show no sign of a rule that keeps walls apart.

The first 10^100 steps are proved in Lean without a halt: `H175040.no_halt_far` in `lean/JumpRun.lean` of the twin
(`native_decide`). Every move of that simulator is proved, and it uses the true run lengths.

## A halt needs four walls close together (25 December 2026)

For the twin's table, the mirror image of this one: Lean proves that merging pairs of walls never halt while a third wall
stays away, for sweeps without a birth (`lean/Groups.lean` of [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](../1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md)). A computer search with births
finds no halt for up to three close walls. A halt needs four, or the end of the tape and three walls.

Since 26 December 2026 Lean proves this from blank tape, births included, for walls 0 or 1 block apart:
`H175040.halt_needs_crowd` in `lean/LeftEnd.lean` of the twin. A lower bound on the gaps is missing.

Every gap keeps a remainder mod 22 between merges (`lean/Classes.lean` of the twin, kernel). The halting groups of four
walls use 38 of 10,648 triples of remainders, but this run meets such triples about as often as chance predicts (9 of
3,088 up to 10^100 visits), so the remainders give no bound.

## A closed set that fails (27 December 2026)

A 7-state automaton for the tapes at the visits to the right end (state A on a 0) passed every test on 942,008 tapes, but it is not closed: a
tape in it halts after 8,812,278 steps. See the same section of [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](../1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md), which has the same table in a mirror.

## Open

Halting. A proof needs a lower bound on the gaps between walls along this run.

## For later

- The distances between walls.

## Reproduce

```sh
# the wall map against this machine's run (state 2 = C is this machine's A); verify.py takes several minutes
(cd holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD && gcc -O2 -o /tmp/dump c/dump.c && /tmp/dump 400000000 2190 1 2 > /tmp/dump.txt && python3 py/verify.py /tmp/dump.txt)
holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/lean/check.sh
tools/c/tokrun 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD 6000000000 p=0111110,q=011111110,r=011111111110 LR 100000
python3 holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/py/rules.py > holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/lean/Rules.lean
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/lean/check.sh
```

## Deep exact run

No halt in the first 1.96x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 7 cells ran
from blank tape to step 19,669,712,912,571,456,043. It is exact, and at this block size it agrees with the
direct simulator after 2,000,016,338 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/explainer.html`](../../pages/holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/explainer.html)
- [`pages/holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/proof-status.html`](../../pages/holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](../1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

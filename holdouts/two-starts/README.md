# One table, two starts, although the tables differ

Two holdouts can follow the same rules even when their tables differ in a move. Example: one machine moves left at some
point, the other moves right, and two steps later it stands at the same place with the same tape. This page lists all such
pairs that a screen of the 608 holdouts found (25 December 2026).

**What it means.** Rules proved for the runs of one machine can be reused for the other. It does **not** mean that the two
halt together: they start in different states, so they are two runs under one set of rules. Only pair 7 comes close
to turning two open questions into one: `lean/WallsATwin.lean` (27 December 2026) proves that its two machines halt together
under one condition on the run, which is not proved; the tapes match as far as tested (about 10^904 steps).

## The screen

For every ordered pair of the 608 holdouts, every renaming of the states and both orientations, `c/near.cpp screen` keeps
the pairs of tables with 6 to 11 equal entries out of 12 (50,718 candidates). It runs the first machine from blank tape, and at every visit to an
entry where the tables differ it runs the second machine from that very configuration too. A pair passes when the two
always come back to the same tape, head and state.

33 pairs passed for 10^5 steps with at least 100 visits. Eight of them were already in `related.json` as machines with the same tapes. The other 25
are below; all of them then passed for 10^8 steps without one exception. Several were noted in a machine's folder before
(for example 4, 6, 9, 13, 14, 16, 22, 23 and 24), and the screen found them again.

| | first machine | second machine | start | mirror | visits in 10^8 steps | status | proof |
|---|---|---|---|---|---|---|---|
| 1 | `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | F | yes | 2,136,152 | both open |  |
| 2 | `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | F | yes | 2,136,152 | both open |  |
| 3 | `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | D | yes | 8,327,695 | both open | `lean/Marker.lean` |
| 4 | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | D | yes | 2,941,245 | both never halt |  |
| 5 | `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | E | no | 2,046,727 | both open |  |
| 6 | `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | C | yes | 26,166 | both open | `lean/Gas.lean` |
| 7 | `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | C | yes | 16,675,004 | both open | `lean/WallsA.lean` |
| 8 | `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | D | yes | 2,133,349 | both open |  |
| 9 | `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | F | yes | 2,048,827 | both open |  |
| 10 | `1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---` | `1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD---` | C | yes | 7,220,965 | both never halt |  |
| 11 | `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` | `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | D | no | 12,486,089 | both halt |  |
| 12 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | B | yes | 10,005,716 | both open | `lean/WallsB.lean` |
| 13 | `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | C | no | 2,133,857 | both open |  |
| 14 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | B | no | 6,562 | both open | `lean/Twin.lean` in the first folder |
| 15 | `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | C | yes | 45,375 | both open | `bb6-holdout/lean/BB6/Starts.lean` |
| 16 | `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` | `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` | F | no | 3,446,510 | both open |  |
| 17 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | E | yes | 10,005,716 | both open |  |
| 18 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | B | yes | 10,005,716 | both open |  |
| 19 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | D | no | 10,005,894 | both open |  |
| 20 | `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` | `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | F | no | 3,223,970 | both open |  |
| 21 | `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---` | `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | C | yes | 12,486,689 | both halt |  |
| 22 | `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | E | no | 16,632,813 | both open | `lean/Twin.lean` in the first folder |
| 23 | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | E | yes | 5,263,019 | both never halt |  |
| 24 | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | E | yes | 13,157,717 | both never halt |  |
| 25 | `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---` | `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | B | yes | 12,487,860 | both halt |  |

"Start" is the state of the second machine in which its table has to be started to follow the first machine from blank tape. The renamings are in `pairs.txt`.

Together with the pairs of equal tables, six open machines fall into one group: `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`,
`1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`, `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`, `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`,
`1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` and `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`. No open machine is paired with a decided one.

## A third machine on one table (26 December 2026)

`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` runs the table of pair 15's second machine in the mirror, from state B, with two extra steps now and then.
The screen missed it. So `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`, `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` and
`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` are one table started in A, C and B. All of it is proved in Lean
(kernel only, `bb6-holdout/lean/BB6/Starts.lean`), also that the three runs never meet.

## Two pairs that hold on every tape (27 December 2026)

The screen above misses pairs in which one state is only a stepping stone: it also starts the second machine in the middle of a
detour, where the two need not agree. `c/alltape.cpp` leaves such states out and asks for more elsewhere: from related states the two
machines must come back together, or both halt, on **every** tape. On the 465 open machines (detours up to 40 steps) it
finds the pairs of equal tables, pair 14, and two new ones:

| | first machine | second machine | start | mirror | the detour | proof |
|---|---|---|---|---|---|---|
| 26 | `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | B | no | through F, 3 steps each | `lean/Twin.lean` in the first folder |
| 27 | `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | C | no | through E, 2 steps against 4 | `lean/Twin.lean` in the first folder |

`halts_iff_twin` (kernel) says in both: from every tape and every state but the stepping stone, one halts if and only if the
other does. So rules and accelerators can be carried over without looking at the run. Pair 26 is also in step from its
own two starts, see its folder. The runs of pair 27 have no configuration in common in 3·10^7 steps of each.

**No further ties.** `c/couple.cpp` follows any two runs side by side, with whatever states they come back in. For the 387 pairs
that last 2·10^6 steps and contain an open machine, the real runs from blank tape were compared (3·10^6 steps each). 45 pairs share more than
100 configurations; all 45 were tied in `related.json` and `equivalences.json` already, directly or through a third machine. One was tied
only through a third machine: `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` runs in step with
`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` from the latter's step 3 on (observed, 10^9 steps, 72,025 detours of 3 steps against 1 or the like).

## Proofs

Four pairs are proved in Lean (kernel only, no `native_decide`): `one_table` in each file says that the first machine halts from blank tape
if and only if the second table, started in the state of the column "start", does. Two small automata describe the tapes of the first run (19 to 46
abstract configurations), and for each of them a finite check shows that both tables come back together (`TM.Sync`). `py/pair.py` finds the automata and writes the file.
Pairs 14 and 22 were proved before, by hand.

For pairs 1, 11, 15, 16 and 20 the same search shows that no pair of automata with up to 6 states each is enough. The tapes of
those runs need a finer description. The rest (2, 5, 8, 9, 13, 17 to 19, and the decided pairs) were tried with windows of 4 to 10 cells
(18 with 4 cells) only, without success, except that pairs 11 and 23 close with windows of 6 and 4 cells; those two are not written in Lean, because both machines are decided.

## Do the runs meet?

If the two runs ever had a configuration in common, the two halting questions would be one. `c/meet.cpp` finds none in 5·10^8 steps of each run,
for any of the 25 pairs. `tools/endscreen/tailpair.cpp` also looks for runs that differ only near one end of the tape, the way
[the ray pair](../ray-pair/README.md) was tied. It finds nothing in 10^8 steps for the 18 pairs of open machines. A later meeting is not excluded.

## Reproduce

```sh
g++ -O2 -pthread -o near holdouts/two-starts/c/near.cpp && g++ -O2 -pthread -o meet holdouts/two-starts/c/meet.cpp
./near screen holdouts/negative_results/BB6_holdouts_608.txt 1e5 6 200 20     # 15 s on 4 cores; also prints near misses
./near pairs 1e8 200 < holdouts/two-starts/pairs.txt                          # under 2 minutes
./meet 5e8 < holdouts/two-starts/pairs.txt                                    # under 1 minute
holdouts/two-starts/lean/check.sh
holdouts/two-starts/lean/check_wall_far.sh     # 10^2000 steps of the first machine of pair 7 (WallsAFar.lean), about two minutes
g++ -O2 -o alltape holdouts/two-starts/c/alltape.cpp && ./alltape holdouts/BB6_holdouts_465.txt 16 0                       # 25 s
g++ -O2 -pthread -o couple holdouts/two-starts/c/couple.cpp && ./couple holdouts/negative_results/BB6_holdouts_608.txt 1e5 30 3000   # 3 s
```

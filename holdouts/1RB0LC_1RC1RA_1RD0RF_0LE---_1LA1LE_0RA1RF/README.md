# 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF

Group G08 (two-sided square-root growth). Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 1RA |
| C | 1RD | 0RF |
| D | 0LE | --- |
| E | 1LA | 1LE |
| F | 0RA | 1RF |

## What it does

Full sweeps over a row of periodic regions. With `c = 110`, `q = 010110101101010110101101` (24 cells) and
`s = 101010110110110` (15 cells), at the left-end turn of step 7,087,597 the tape is (`X = 10`)

    B> c^2 0 c^2 X c X c 1 q^40 0 X c X c X^2 c X^3 c^2 X c X s^36 X c^6 X s c X^5 s c X^16 s c X^38 c X c X^78
       c^2 0 c^2 X^157 1 c^3 ... (1 0 1 c^3)^many ... irregular right end

The runs of `10` roughly double in length (5, 16, 38, 78, 157). Counting copies at the left-end turns: the q-run
grows from 3 (step 561,704) to 111 (step 4,263,440) while the s-run shrinks from 50 to 7; by 4.7·10⁶ both are gone
and q starts again; from 5.9·10⁶ to 1.2·10⁷ an s-run of 35–36 copies sits still while q grows to 109 and the region
of `101110110110` further right shrinks. It looks like a counter whose digits are whole regions.

Passes (proved for any n): A moving right rewrites q (rotation `011010110101011010110101`) as
`100111001111100111001111`, 32 steps a copy (`pass_right_q`); C moving left restores it, 68 steps a copy
(`pass_left_q`); A turns each `011` into `100` (`pass_right_c`). These need `set_option maxRecDepth`.

The only halt is D reading a 1, and D is entered only from C reading a 0: `C> 0 1` halts (`halt_C`).

## Status (27 December 2026)

Open. Lean, kernel: the halting configurations, every way to a halt (`B> 0 0 1` two steps before), the three passes over the regions. Lean, compiled evaluation: **no halt in the first 2·10^14 steps** (checked accelerated simulator `tools/lean/TM/RSim.lean`). The same table started in another state is described by eleven rules proved in Lean (see *Eleven rules* below). Trusted, not proved: no halt in 1.2·10^20 steps of the C++ accelerated run. Heuristic: random short tapes halt early or never, so a late halt looks very unlikely (below about 10^-20, see *How likely a halt is*). Missing: the exact rule of one round on the row of regions.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): `pass_right_q`, `pass_left_q`, `pass_right_c`; `halt_C`.
- `lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, every configuration two steps before a
  halt is `B> 0 0 1`.
- `lean/RSimBound.lean`, `lean/RSimLong.lean` (`native_decide`, the checked accelerated simulator
  `tools/lean/TM/RSim.lean`): no halt in 10^8 steps (`rsim_1e8`, part of `check.sh`, 45 s) and in 2·10^14 steps
  (`rsim_long`; `check_big.sh`, about 2 minutes). The simulator is rsim (`c/rsim_fast.cpp` of the T3 sibling) with
  every move proved: learned crossing rules are checked by a run of the machine before use, and each sample-level jump
  is checked by one symbolic period with the counts as linear forms. `RSimRun.lean` holds the run as a definition so
  that `check_big.sh` compiles it with the machine.
- `py/turns.py` (heuristic): the tape as words at the end turns.

## What is open, next steps

The round-trip rule on the row of regions (which region feeds which, and the rebuild when one runs out), then an
invariant from it that keeps D off a 1. The doubling runs of `10` suggest the digits of a binary-like counter.

## Eleven rules (27 December 2026)

This is the table of `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF` started in state B (in a mirror). Eleven rules proved
there for every tape describe that table, and a halt means meeting one local pattern. The run of this machine was
followed there for 5·10<sup>9</sup> steps. See
[that machine's section](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/README.md#eleven-rules-and-what-a-halt-seems-to-need-27-december-2026).

## How likely a halt is (27 December 2026)

**Result (computed, not proved): a halt gets much rarer with age. A run of this table that has not halted after a few
thousand rules has, as far as can be measured, settled for good.** The four machines with this table are far beyond that
age. All numbers use the ten list rules proved in the folder of
[`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`](../1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF/README.md#the-tape-as-two-lists-of-run-lengths-27-december-2026).

Random starting tapes in all four modes (`c/odds.cpp`, `starts`), and how many of those still running halt at each age:

| age in rules | up to 8 runs a side, 4,000,000 tapes | up to 40 runs a side, 100,000 tapes |
|---|---|---|
| 10 to 32 | 55,544 (1.4%) | 1,332 (1.3%) |
| 32 to 100 | 184,305 (4.7%) | 7,585 (7.7%) |
| 100 to 316 | 53,512 (1.4%) | 15,439 (17%) |
| 316 to 1,000 | 937 (0.025%) | 12,610 (17%) |
| 1,000 to 3,160 | 8 (0.0002%) | 1,970 (3%) |
| 3,160 to 10,000 | 0 | 53 (0.09%) |
| later | 0, up to 15,000 rules | 0, up to 100,000 rules |

Of 20,000 short tapes followed for 3·10^6 rules and 1,500 followed for 10^8, none halted after rule 1,000. A longer random
tape takes longer to settle, and then the rate falls in the same way.

**The danger does not come from short tapes, it comes from disorder.** Take a tape of this machine's run and change a few
neighbouring runs (`changes D`). With 8 runs changed about 1 tape in 10 halts, and that share is the same on a tape of 56
runs (8.0%), 416 runs (9.3%) and 4,128 runs (10.6%). With one run changed it is 0.6% or less. So what protects the real run is that its
rules never build such a disordered place: its tapes are 20 to 120 periodic pieces, however long they get.

**No proof came out of it.** Random tapes put together only from pieces of 5 neighbouring runs seen in the four real runs did not halt (0 of
1,000, 3·10^6 rules each), but they make new pieces, and after one or two rounds of adding those some tapes halt; with 8 neighbours the same happens. The
real runs themselves still make new pieces of 5 at a steady rate, one or two thousand for each factor 3 in age (lengths from
12 up taken modulo 12). An invariant has to describe the settled tapes in a longer-range way.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/lean/check.sh
holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/lean/check_big.sh   # 2·10^14 steps, checked simulator, about 2 minutes
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/py/route.py        # rewrites lean/Route.lean
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/py/rules.py        # rewrites lean/Rules.lean
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/py/turns.py 1.2e7 L  # the tape at the left-end turns
g++ -O3 -march=native -fopenmp -o odds holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/c/odds.cpp && ./odds starts 4000000 1.5e4 8 && ./odds changes D   # 2 minutes
```

## Start B of a PR 93 neighbour table (22 November 2026)

This machine is the table of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF started in state B, mirrored (see Related machines). With E and F of that machine
exchanged and its halting detour replaced by one step, the table is `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LE`, which is DeepMind's busycoq PR 93 table T3
with one transition (E1) changed. Of PR 93's 18 basic macro rules, 14 still hold; the four that pass through E1 change:
this table writes the digit D k followed by a stray 10 where T3 writes D (k+1), and a call that meets 10 10 runs on to the right end instead of returning. So PR 93's engine does not carry over to this table, from any start. Details, and Lean proofs of
the changed rules, are in [1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/README.md#pr-93s-engine-on-this-table-22-november-2026).

Run for a halt from this start: the accelerated simulator `rsim.py`, validated against direct simulation at 6 points up to 10^10 steps,
went 225,538,757,990,671 steps from blank tape in 20 minutes without a halt (82 jumps).
Its faster C++ port [`c/rsim_fast.cpp`](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/c/rsim_fast.cpp) (same trajectory as
`rsim.py`; tape equal to direct simulation at 4 points up to 10^10) went **122,501,965,489,001,108,659 steps (1.2·10^20)**
in 3 hours without a halt (136 jumps, 1.8·10^10 rules; 22 November 2026). It reached 1.2·10^20 after 11 minutes; after
that no jump applied and the rest of the run crossed sweeps rule by rule. The jumps are validated, not proved.
The Lean rebuild of rsim (`lean/RSimLong.lean`) follows the same trajectory with the same jumps and proves the first
2·10^14 steps. From 2.25·10^14 to about 10^15 no long jump applies (a binary-counter-like row of `(01)^k` blocks whose
separators change on every sweep), and rsim crosses that stretch sweep by sweep in about 10 minutes before its jumps
cascade to 10^20; the Lean simulator is about 25 times slower there.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF 1200
g++ -O2 -std=c++17 -o rsim_fast holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/c/rsim_fast.cpp
DECADES=1 ./rsim_fast 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF run 10500 out.json
```

## Write-only test at the left end (27 November 2026)

The end-signature screen of 27 November listed this machine's left end as a candidate for a finite end controller
beside a write-only bulk, the structure of DeepMind's proof of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE. The direct
test (10^9 steps; a trip leaves a 24-cell window at the end and goes more than 1,000 cells further): **fails on one end word**.
Computed, not proved: 6,329 deep trips from the left end fall on 8 end words. Seven always give the same return state. The eighth (570 trips) gives two, and no context up to 64 cells separates them. Trips take 8.8 steps per cell of depth: these are sweeps. Details and the other 11 candidates: [`recent-proofs/followup/write-only-test.md`](../recent-proofs/followup/write-only-test.md).

## Shifted-cycle test (10 December 2026)

Tested for a shifted cycle, the closing argument of busycoq PRs 143 and 145 (a checked period of the accelerated
simulator that comes back with no count smaller): **none**. Neither the Python search nor the compiled Lean search
(`tools/lean/TM/RSimCycle.lean`, which would have produced a proof) finds such a period. Every repeating period here
has a count that shrinks. Details: [`tools/shiftcycle/README.md`](../../tools/shiftcycle/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF`](../1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`](../1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C
- [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF`](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->

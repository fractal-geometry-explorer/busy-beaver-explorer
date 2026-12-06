# 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---

bbchallenge id 118323, group G10 (one side grows like √t, the other like a smaller power). Family: **bouncer over a 10 background with a defect gas**. Halting from blank tape: **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 0RA |
| C | 0LD | 0LB |
| D | 1RD | 1LE |
| E | 0RC | 0RA |
| F | 1RA | --- |

## What it does

The tape is nearly all `10`. Every pass shifts the background by one cell (six proved shift rules in both phases). The right end grows like t^0.6 (88,047 cells after 10^9 steps), faster than a plain √t bouncer: most passes do not reach the left end at all.

The left end is reached rarely and moves only 153 cells in 10^9 steps; at those visits the left edge reads `: 1 : 1 . 1 . 1 …` or `. 1 . 1 …` (a double gap or none), and isolated defects (`00`, `11`, `000`) sit in the background, e.g. `… 1 0^2 1 0 1 0^2 1 0 1 … 1 0^3 1 0^2 1 0 1 …` near the right end at step 9,264.

So the head turns somewhere inside the tape most of the time; the turning points are set by the defects. We have not found the rule that decides where a pass turns.

## Halting

F reading 1 halts; in the 5-cell closed language with `0101x`/`01001` on the left and `10…` on the right.

Closed tape language with 5-cell windows (`python3 -m bbtools.ctl M 5`, trusted Python check): a halt (F reading 1) needs `01001`, `0101x` or `01010` to the left and a right side starting `10`.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- `lean/Sweeps.lean`: 12 shift rules, kernel-checked: A, B and F shift `10`↔`01` rightward; B and C cross leftward unchanged (`sweep_rA_10`, `sweep_rB_10`, `sweep_lC_10_1`, `sweep_rA_01`, `sweep_lB_01_0`, `sweep_rF_01`, `sweep_rA_1010`, `sweep_rB_1010`, `sweep_lC_1010_1`, `sweep_rA_0101`, `sweep_lB_0101_0`, `sweep_rF_0101`). Found by trying every state and direction on one copy of each background word with `bbtools.symtm` (`_one_copy_right`, `_one_copy_left`), then `symtm.prove`.

Everything else here is observation of the run (heuristic) or a trusted computation, as marked in `status.json`. Nothing proved here decides halting.

## Evidence and how to reproduce

```sh
./tmrun 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 1000000000 records 100000      # tapes at each new cell
./tokrun 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 1000000000 a=10,b=110 L 100000 # the tape as words at the left end (R for the right)
python3 -m bbtools.ctl 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 5                # (from tools/py) the closed language and its halts
```

## The left end (6 December 2026)

Work on the plan of 5 December: sample the tape at every visit to the left end, find how the end word changes, and
search for a closed language for that end alone. The end words are simple; the plan itself does not work, and the
left end stops being visited at all.

**The visits come in a cycle of four** (heuristic, every visit to step 1.97·10^9). Each time the head comes back to
the left end after an excursion of more than 30 cells, the tape reads, with the head on the first cell shown:

    C:  # (10)^a 0 (10)^b 0 …          D:  # 1 [0] 0 (10)^a 0 …
    D:  # 1 (10)^a 0 (10)^b 0 …        B:  # 0 [0] 0 (10)^(a-2) 0 …

(`#` is blank tape). Between two C visits the first block `a` drops by one.

**The separators drift, odd ones left and even ones right** (heuristic). At a C visit the whole tape is blocks
`(10)^a1 0 (10)^a2 0 … 0 (10)^ak` followed by a short right-end region. Between two consecutive C visits every block
changes by −1, +2, −2, +2, …: the i-th separator moves one block left if i is odd and one block right if i is even.
`py/cvisit_blocks.py` checks this on all 78 pairs of consecutive C visits up to step 1.97·10^9 (`c/cvisits.c`): the
rule holds for every block except the last one to five (the right end, where new separators are made), the blocks
near a closing pair that meets (the gap between an even separator and the next odd one shrinks by 2 per cycle), and
three absorptions at the left end. An absorption happens when `a1` reaches 2: the first separator vanishes into the
end, blocks 1 and 2 merge (`[2, 40, 2] → [41, 4, 289]`, `[2, 82, 212] → [83, 213, 292]`), and since every separator
is now one place lower in the list, every later separator reverses direction. The number of separators grows by one
or two per cycle (8 at step 2·10^5, 94 at 1.96·10^9).

**The left end is abandoned after step 1,966,325,475** (trusted, `c/endwatch.c`, plain direct simulation). That is
the last step at which the head is within 1000 cells of the left end (cell −325, last new cell at step
1,964,980,181). In every window of 10^9 steps from 2·10^9 to 2·10^10 the head stays at least 97,414 cells away. The
passes now turn at separators deep in the tape in the same four-visit pattern (at step 3·10^9: cells 264,480 − 2k
and 253,774 − k from the left end, alternately), so the left part of the tape is frozen for as long as no pass
crosses that pair. Its two table-mates behave the same way (below).

**A closed language for the left end alone cannot settle halting** (trusted searches, no certificate). The window
language of `bbtools.ctl` with 7 cells closes (10,676 abstract configurations) but allows a halt *inside* the tape
(F reading 1 with left window `0101001`, a separator four cells behind A), not only at the left end as the 5-cell
language suggested; with 8 cells it does not close within 100 rounds. `py/endctl.py` refines the windows by the exact
last L cells before each blank end, remembered while the head is away. With K = 5, L = 6 it closes with 952 halting
abstract configurations, 896 of them inside the tape; with K = 6, L = 8 it closes with 5,850, of which 5,760 are inside
the tape; with K = 7, L = 10 it was still growing at 4.6 million abstract configurations. So the halting pattern
(A meeting `11`) is a local event that any part of the tape could produce in a window abstraction, and a proof has to
control the separator collisions in the bulk as well as the ends.

**What would work instead.** The separator list is a particle system with exact rules seen so far: drift by one block
per cycle with alternating directions, a merger when a closing pair meets, an absorption with a global direction flip
at the fixed end, and creation at the growing end. A proof would state the drift as a block rule with symbolic gaps
(the shift rules in `lean/Sweeps.lean` are its pieces), then list the merger, absorption and creation events
symbolically and check that none of them can put `11` in front of A.

```sh
gcc -O2 -o endwatch holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/c/endwatch.c
./endwatch 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 20000000000 L 1000000000 1000    # ~2.5 min
gcc -O2 -o cvisits holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/c/cvisits.c
./cvisits 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 2000000000 > visits.txt && python3 holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py/cvisit_blocks.py visits.txt
python3 holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py/endctl.py 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA--- 6 8 6         # ~1 min
```

## For later

Record the turning points of the passes and the defect positions; the t^0.6 growth suggests passes of geometrically distributed length.

## First look

Growth class **power/sqrt** (left: power, exponent 0.254; right: sqrt,
exponent 0.607). After 1,000,000,000 steps: 143,859 cells visited (153 left of the
start, 88,047 right), 71,897 ones.

- left, step 715,326,200: `E>0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 731,186,900: `D>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 969,513,405: `1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 985,172,593: `1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Deep exact run

No halt in the first 9.30x10^17 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 4 cells ran
from blank tape to step 930,714,372,877,348,461. It is exact, and at this block size it agrees with the
direct simulator after 2,000,000,349 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/explainer.html`](../../pages/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/explainer.html)
- [`pages/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/proof-status.html`](../../pages/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`](../1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`](../1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A; it is this table started in state F

<!-- end of related machines -->

# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---

bbchallenge id 144992. One of the six-state holdouts. **A base-5 counter of drifting walls**; whether it halts is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RC |
| B | 1LC | 0RD |
| C | 0LD | 0LC |
| D | 1RE | 0LA |
| E | 0LE | 1RF |
| F | 0RA | --- |

## What it does

Sample the run each time the head is at the left end in state D reading a 1. The tape is then runs of the block `1000` (written `c`) separated by **walls**, each one of the five words `1001`, `1001100`, `100110`, `10011`, `10010` or a single `0`, and ends with `1001`:

    step 9,999,665,187:  c^7437 10011 c^16515 10011 c^12050 1001100 c^16916 10011 c^8570 10011 c^3595 1001 c^9202 0 c^155 1001

- **A sweep.** The head crosses the first run rightwards (`1000` becomes `0101`, 4 steps a block), changes the first wall, and zigzags back (6 steps a block, `0101` back to `1000`). The first run grows by a block a sweep, so the left side of the tape grows like √t (the *sqrt* side of the triage).
- **Digits.** A wall cycles `1001 → 1001100 → 100110 → 10011 → 10010 → 1001`; the step out of `10011` carries into the next wall. The walls are the base-5 digits of the number of sweeps, lowest first. The right end moves only when every digit is at `10011` (an overflow): every wall becomes a single `0` (a digit that turns into `1001` at the next carry that reaches it) and a new lowest digit is born at the left end, so overflows come about five times further apart each time: logarithmic growth (the *exp* side). 19 overflows in 10,000,000,000 steps.
- **Drift and mergers.** A wall shifts right by two blocks per cycle, so lower digits catch up with higher ones; when the run between two walls is used up they merge into one (13 mergers in 10,000,000,000 steps).
- **Halting.** The only halt is F reading a 1. Here E's 1-transition (1RF) is part of every sweep, and F always reads a 0 there (F0 → 0RA): in 10^10 steps F was entered 833,395,133 times and never read a 1.

The family shares states A–D and differs in E and F (that is, in what a merger does): `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`. The lead machine's folder (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---`) holds the family's scripts.

## What is proved, computed, conjectured

- **kernel**: The halting configurations. The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. (step_none_iff, lean/Blank.lean)
- **kernel**: No halt in the first 10,000 steps. The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (blank_runs_kernel, lean/Blank.lean)
- **native**: No halt in the first 10^7 steps. The same run, evaluated by compiled code. (blank_runs_native, lean/Blank.lean)
- **trusted**: No halt in the first 10^9 steps. The C simulator tools/c/triage.c runs 10^9 steps without a halt; at the end 72,569 cells have been visited and 19,554 of them hold a 1. (holdouts/triage.json)
- **kernel**: The sweep and carry rules. With the head in state D on the first 1 at the left end, 0^∞ D> (1000)^(x+1) W (1000)^(y+1) R, one sweep moves the first wall W one step along its cycle 1001 → 1001100 → 100110 → 10011 → 10010 → 1001, for every x, y and every tape R (four theorems, one per shape that does not carry). From 10011 the sweep carries: it also moves the second wall one step (four theorems, one per shape of the second wall that does not carry on). The step counts are linear in x. (sweep_w0 … sweep_w4, carry_w0 … carry_w4, lean/Walls.lean)
- **trusted**: No halt in the first 10^10 steps. The C simulator (tools/c/tm.h) runs 10^10 steps without a halt; at the end the tape has 7 walls. Along the way the counter overflowed 19 times (every wall in shape 10011 at once: the carry runs off the right end and the tape grows there) and walls merged 13 times. (py/walls.py in the folder of 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD…)
- **trusted**: Where F comes in. Here E's 1-transition (1RF) is part of every sweep, and F always reads a 0 there (F0 → 0RA): in 10^10 steps F was entered 833,395,133 times and never read a 1. (py/walls.py)
- **trusted**: The merger table: harmless only when the neighbours are far. Symbolic runs (py/merger_table.py in the folder of 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---, bbtools.symtm; the gaps written as exact numbers or as N plus a symbolic count, any tape beyond) of a merger of two walls, for all 36 pairs of shapes, the walls 0 to 2 blocks apart and any of the six shapes beyond: with the merging pair at the left end, it returns to the ordinary wall form without a halt when the next gap is 2 or more blocks (648 of 648 cases for 2, 3 and 4; smaller gaps not tried); a merger deeper in the tape, with another wall on its left, is harmless when that wall is 11 or more blocks (1,296 of 1,296 cases for 11 and 12; smaller gaps not tried). Close neighbours do make it halt, and so do ordinary-looking tapes: random wall tapes with every gap at least 8 halt in 2 of 400 cases within 2·10^7 steps, always through two mergers close together. So no table of single mergers can close: the machine halts only if some merger happens while a neighbouring gap is small, which is the family's drift condition (two exceptional events close together) in wall language.
- **trusted**: n-gram CPS fails. The n-gram closed position set decider of the Coq-BB5 paper finds a (spurious) path to the halt for windows of 3 to 7 cells with or without history, and for the lead machine of the family up to 40 cells: windows cannot tell how the walls are spaced. (tools/c/ngramcps.c)
- **open**: Does it halt from blank tape? Not known. It would halt only if some merger of walls (or edge event) put E on a 1 followed by a 1. A single merger never does when its neighbouring gaps are not small (the merger table above), but two mergers close together can, and ordinary wall tapes that halt exist; so no table of mergers closes, and a proof must show that mergers never come close together (the family's drift question).

## The counter as rules on the gaps (25 December 2026)

At a sample point the tape is `c^g0 W1 c^g1 W2 ... Wk c^gk 1001` (c = `1000`, W a wall). Read off the run and checked
against exact runs (`py/wallrun.py`, trusted), one sweep does this:

- g0 grows by 1, and the carry runs over the walls in shape `10011`, which become `10010`, to the first wall W_j in
  another shape;
- W_j moves on: `1001` to `1001100` takes one block from g_j; `1001100` to `100110` and `100110` to `10011` change no
  gap; `10010` to `1001` moves one block from g_j to g_(j-1); the single `0` an overflow leaves becomes `1001` and
  takes one block from g_(j-1);
- it takes 12 g0 + 43 steps, plus 12 g_i + 30 for each gap g_i the carry crosses, minus 30 when W_j was a `0`.

The first sweep rule and the one-wall carry are the kernel lemmas above; carries over several walls are checked
only by the exact runs. So each wall is a base-5 digit whose cycle takes two blocks out of the gap to its right and
gives one back to the gap on its left: **every gap except g0 loses 9 blocks per cycle of the wall to its right**, and
the gaps run out one by one, lowest digits first. That is where the mergers come from. A gap is born at an overflow
(the old g0, which grows by 1.2 blocks per sweep), so the gaps near the right end are small and nearly frozen (the
last gap was 154 or 155 blocks at every point looked at between 10^20 and 10^60 steps).

**Accelerated run (trusted).** `py/wallrun.py` runs whole digit cycles in one move: with the walls below W_m all at
`10010`, the sweeps until W_m moves are one affine map on the gaps, built from the one-sweep rules, used only when no
gap it touches can drop below 3 blocks. Every other sweep (mergers, overflows, a wall that is not one of the six
reached by a carry) is run exactly by a run-length simulator whose shift rules come from simulating one copy of a
word, so they are exact by construction. Checked: the run from blank tape by that simulator alone gives every sample
point up to 3·10^8 steps; the accelerated run passes only through those samples, with the same step counts, and it
also gives the tape of `walls.json` at step 9,999,665,187. Result: **no halt in 1.02·10^300 steps** (225 seconds, 215
walls at the end, 11,819 sweeps run exactly). This passes the region-memo run (1.31·10^217).

**Two mergers at once.** The open case is two mergers close together. At every sweep run exactly after 10^20 steps
(11,347 of them), the adjacent pair of gaps whose larger member was smallest was, at worst, a gap of 1 to 3 blocks
next to one of 8,481 (at about 10^39 steps): the mergers seen happen one at a time, never with a neighbouring gap
anywhere near 0.

## Sweeps over any number of walls, in Lean (27 December 2026)

`lean/Sweep.lean`, kernel only (axioms `propext` and `Quot.sound`). A sweep is cut into pieces that hold for any tape
around them, and the pieces are chained by induction over the list of walls the carry crosses:

- *right pass* (`right_pass`): from the left end the head crosses the first run of blocks `1000` and then every wall
  `10011` with its gap (6 steps a block, 13 a wall), for any number of walls and any gaps, even empty ones;
- *bounce*: what comes next is settled by a short piece of tape (`b_*`);
- *return* (`ret`): back to the left end (6 steps a block, 17 a crossed wall), turning each crossed `10011` into
  `10010`.

`sweep` puts them together for any bounce. With `1001`, `1001100`, `100110` read as `10011` followed by `000`, `00`,
`0`, one bounce (`b_m0`: the `0` after a crossed wall joins it) gives all three steps of the digit cycle at once
(`sweep_m0`); the others are `10010` followed by a block (`chain_w4`), a single `0` (`sweep_z`, `sweep_z0`), and four
rare merger bounces. The overflow, where every wall the carry meets is `10011` and it reaches the final `1001`, is
`sweep_overflow`: the head comes back in another loop (`o_ret`), each crossed wall becomes `0` with one more block
on its left, and a new wall `1001` is born at the left end; `s_hat` is the sweep right after it.

A merger of two walls can leave a `1001` followed by `000`, or by `010 1000`. When the carry reaches such a wall the
head turns back in the overflow loop exactly as at the final `1001`, so the overflow happens inside the tape:
`sweep_overflow_at` proves it for any number of crossed walls and any turning point, with the two cases
`sweep_overflow_000` and `sweep_overflow_010` (all kernel-checked). The rest of the tape after that wall is left alone.

`python3 py/bounces.py 10000000000` (35 s, with `c/ctx.c`) counts which bounce each sweep of the run from blank tape
meets, and `python3 py/bounces.py FILE` reads a saved output of `c/ctx STEPS 40` instead (10^11 steps: 6 minutes).
**Of the 254,226 sweeps of the first 10^11 steps, 254,224 are instances of these theorems.** The other two are sweeps
at the end of the tape at steps 3,635 and 5,056, inside the first 10,000 steps that `Blank.lean` runs in the kernel.

The machine can only halt in one way: F reads a 1 only right after E has read a 1, and that happens only when D reads
a `0` with `11` just to its right (D writes 1 and steps right; E reads the first 1 and steps right; F reads the second).
So it halts exactly when a sweep puts D on the `0` before the `11` of a wall in the wrong phase. A search over all
bounce contexts up to 16 cells after the crossed run (`P` or `M` on the left) finds 60 halting ones, all ending in
`1011`, and none of them occurs at a sample point of the run.

## Never halts if every sample point is a proved sweep (Lean)

`lean/Never.lean` (kernel-checked, axioms `propext` and `Quot.sound` only) states the reduction:
`never_halts_of_cov`: if every sample point `⟨blank, R, D⟩` with `R 0 = true` of the run from blank tape at or after
step 5,477 has `Cov R`, the machine never halts. `Cov` lists the starts of the proved sweeps: the first run
`(1000)^(x+1)`, any carried walls `10011 (1000)^g`, then one of the bounce words `100110`, `100101000`, `1001010011`,
`10010100101000`, `11`, `101000`, an overflow (`1001` then blank tape, `1001000`, `10010101000`), a single `0` after
at least one block, or the tape `10011000…` left by an overflow. `next` turns each case into the next sample point
after at least one step (the sweep theorems now give `Reach1`, a run of one step or more), and the start, the sample
point at step 5,477, is computed by the kernel. `c/cov.c` checks the hypothesis directly on the run, with no help from
`py/bounces.py`: `cov 100000000000 5477` (6 minutes) finds all 254,191 sample points from step 5,477 up to 10^11 steps `Cov`.

How the walls collide, as the run shows it (steps 1,950,777 to 1,992,118 are an example): when the gap in front of
a wall closes, the wall on its left keeps counting while touching it (`1001100 1001`, `100110 1001`, `10011 1001`,
`10010 1001100`), and when it reaches `10010` the two merge into `100`, that is `1001` followed by `000`. The next
carry that reaches it is an overflow inside the tape (`sweep_overflow_000`): a new wall is born at the left end and the
merged wall goes on as an ordinary `1001`. The merger word `1001010` is the other wall at which a carry
overflows inside the tape (`sweep_overflow_010`).

## The counter's arithmetic, collisions, and how it could halt (27 December 2026)

**Digits and gaps.** Write a sample tape as `(1000)^g0 W1 (1000)^g1 W2 … Wk (1000)^gk 1001`, each wall a digit:
`1001` = 0, `1001100` = 1, `100110` = 2, `10011` = 3, `10010` = 4, and `0` (left by an overflow). A sweep carries
through the leading 3s (each becomes 4) and changes the first other wall: `0` takes a block from the gap on its left
and becomes 0; 0 becomes 1 and the gap on its right loses a block; 1 becomes 2 and 2 becomes 3 with no gap change; 4
becomes 0 and moves one block right (left gap +1, right gap −1). The first run always gains a block. When the carry
reaches the end (or a merged wall `100`, below), it is an overflow. These rules match every sweep of the run in
which no two walls touch (`py/hybrid.py` runs them; the exact form of each is a theorem of `lean/Sweep.lean`).

**Rounds.** From one overflow to the next, the gap m places from the right end shrinks by exactly 9·5^(m−2) blocks
(the last gap by 0), apart from ±1 at a few events, and a new wall is born at the left end with a gap of about
6·5^(n−1), less than the 9·5^(n−1) it will lose in the next round. So walls collide in almost every round.

**Collisions.** When a gap closes the two walls touch and form one merged word. The left wall keeps counting while
touching; when it reaches 4 the pair resolves: into one wall, into the word `100` (that is `1001 000`, at which the
next carry overflows inside the tape), or into nothing (the two walls vanish and their gaps join). Every touching pair
of digits resolves without halting when the walls around it are far away. The run makes exactly 40 merged words.

**How it could halt.** Three walls close together can halt: `lean/Triple.lean` proves in the kernel that
`0^inf D> (1000)^3 1001 (1000)^4 10011 1000 1001 (1000)^40 1001 (1000)^40 1001 0^inf` halts after 2,954 steps.
`py/triples.py` finds 44 of the 3,456 tapes with three walls at gaps 1 to 4 that halt, all with a gap of 1 or 2
next to the middle wall. So the run halts exactly if two collisions ever happen at nearly the same place and time.

**Far past 10^11 steps.** `py/hybrid.py` simulates one sweep with these rules, and with the machine itself on a
small window when walls touch; it agrees with every one of the 99,191 sweeps from step 5,477 to 10^10 steps (dump
from `c/dump.c`). `py/accel.py` adds whole counter cycles at once (memoized gap changes, used only when no gap can
close on the way). From step 5,477 it reaches 1,008 rounds (about 10^122 sweeps) in 20 minutes with no halt
and no event the window cannot settle. At every collision the next wall is at least 8 blocks away (in round 4), at
least 32 from round 9 on, and the distance grows exponentially with the round (median about 10^100 blocks by round 850).
If the positions were random, the chance of a halting near-triple after round 26 (10^11 steps) would be about
`Σ 3/distance ≈ 10^-3`, nearly all of it before round 150.

So the machine probably runs forever, but a proof would have to show that two collisions never come within a few blocks
of each other, a question about the gaps' base-5 arithmetic for all time.

What is left for a proof is the arithmetic of the counter: which walls meet when a gap between them closes, and
that every merger word the run makes is one of those the theorems cover.

## A proved round map: no halt in the first 1.6·10^122 steps (Lean, 27 December 2026)

The gap rules above are now a checked round map. `lean/Rounds.lean` writes a sample tape as words and gaps and makes one
sweep (`step1`, proved by `step1_sound`) for every case the run meets: the standard moves, bounces at merged words, the
three overflow shapes, the single `0` wall, the turn right after an overflow, and the merged wall `10010100` that a
sweep crosses like two blocks (the gaps on both sides join). `lean/Jump.lean` adds whole cycles at once. A move `JR`
lists the wall states after it, the change of the first run and of each gap, the least value each gap must have before
it, and a lower bound on its steps; `Sound` says what that means for every tape after the moved walls. The moves are
`Pj` (a sweep that bounces at the first wall not in state 3, then the whole cycle of the walls below it) and `F m` (the
whole cycle of the lowest `m` walls, from all in state 4 to all in state 3), built as `F (m+1) = F m; Pj 4; Pj 0; Pj 1;
Pj 2` and proved sound by induction on `m` from the single-sweep moves. The checker `drive` takes the largest whole
cycle of leading walls in state 4 that fits, else a `Pj` move that fits, else one sweep `step1`.

`lean/Bound.lean` runs the checker from the sample point at step 5,477 for 539,178 moves (`native_decide`, checked
by `lean/check_long.sh`: about 2 minutes, 20 seconds of it the run) and proves `runs_bound : ∃ c, steps (16 · 10^121) init = some c`: the machine runs at least
1.6·10^122 steps from the blank tape without halting. These moves cover the first 1,008 rounds. `py/jumpcheck.py` is
the same checker in Python; it agrees with the log of `py/accel.py` at every one of the 1,008 rounds and with the
Lean run's step count.

## Notes for later

A non-halting proof looks within reach but is more than a day of work: describe the configurations at the sample points as walls and gaps (gaps as exact small values or a symbolic n + k), prove the sweep, carry, merger and edge rules for every combination that can occur (the merger runs of `py/collisions.py` are the start), and show the set is closed. A closed-tape-language search over macro tokens (blocks and walls instead of cells) is the other route; windows of cells (n-gram CPS up to 40) are not enough.

<!-- F05 -->

## Family F05: next to the forty-machine core

The family plan groups this machine with the nested block counter, 40 holdouts that are the core `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_??---` in different frames. This machine's table is not a renaming or mirror image of that core, so the family's Lean theorems are not proved for it. Compared with [`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA`](../1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA/README.md): its run has the tape and head of a configuration of the other run for 8,330,405 of its first 10^7 steps, in the same order (`holdouts/related.py`, relation “same tapes, another pace”). That is an observation, and the two halting transitions are read in different situations, so one halting question does not settle the other. The family's records are in [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](../1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/README.md).

<!-- end F05 -->

## One table, two starts (25 December 2026)

Started in state B (not A), this machine's table follows the run of [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`](../1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---/README.md) in the mirror, except for a few extra steps where the tables differ. This is proved in Lean (kernel, `../two-starts/lean/WallsB.lean`).

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## Pages

- [`pages/holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/explainer.html`](../../pages/holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/explainer.html)
- [`pages/holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/proof-status.html`](../../pages/holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/lean/check.sh
holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/lean/check_long.sh   # Bound.lean, native_decide, about 2 minutes
python3 holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---/py/walls.py 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA--- 1000000000
python3 holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/py/wallrun.py check 3e8   # about 2 s
python3 holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/py/wallrun.py run 300      # about 4 minutes
python3 holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/py/bounces.py 10000000000  # 35 s
gcc -O2 -o /tmp/cov holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/c/cov.c && /tmp/cov 100000000000 5477  # 6 minutes
python3 holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/py/jumpcheck.py 1008   # the checker of lean/Bound.lean, 15 s
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF`](../1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF/README.md): rename A→D, B→E, C→F, D→A, E→B, F→C; it is this table started in state D

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA`](../1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA/README.md): 8,330,405 configurations, the last at step 10,000,000 here and step 8,330,419 there

<!-- end of related machines -->

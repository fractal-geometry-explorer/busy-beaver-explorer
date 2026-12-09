# 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC

bbchallenge id 5380. One of the six-state holdouts whose halting from blank tape is open (group G10). Family: **a ray among mirror walls: a counter with periodic low levels (2, 8, 32 sweeps) and a chaotic high part**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1LC | --- |
| C | 1RE | 0LD |
| D | 1LC ## What it does (decoded 9 December 2026)

**The ray picture.** Read cell by cell, the tape alternates `1010...` except at *walls*: two equal neighbouring cells
(runs `00`, `11`, `111`, `1111`, `11111`; a zero run longer than 2 stands ahead of the head only in three short
episodes, see Halting). The head behaves like a ray of light between mirrors:

- going right it crosses alternating tape in the four-cell cycle E@1, E@0, F@1, C@0 (E on a 1, then E on a 0, ...),
  going left in the two-cell cycle D@0, C@1; both complement every cell they cross (`1010` becomes `0101`). So a
  stretch of alternating tape is crossed in one *flight*, and the ray's state on the far side depends only on the
  stretch's length mod 4 (going right) or mod 2 (going left);
- at a wall the ray goes through or turns back. Which, depends only on the wall and on the state in which the
  ray reads the wall's first cell (Lean, `lean/Rules.lean`, each rule a finite run with the rest of the tape unknown):

  | wall | rightward ray reads its first cell in E | in the other state (F on a 1, C on a 0) | leftward ray |
  |---|---|---|---|
  | `11`, `111`, `1111`, `11111` | through | back | through (the run moves one cell left) |
  | `00` | back | through | back |
  | `000` | **halts** | back | back |
  | `0000` | back | **halts** | back |

  Going through complements the wall's cells, so a wall changes kind each time a ray crosses it; turning back
  rewrites a few cells, so walls drift.

So the run is a single ray bouncing among some hundreds to thousands of walls; which walls reflect it depends on the
distances between them mod 4. Every sweep starts at the left end, where the head writes two new cells, and ends
when the ray comes back there. The C++ simulator `c/raysim.cpp` runs exactly this: flights are O(log n) (a Fenwick
tree of complements, a set of wall positions), the steps at walls one by one. It agrees with direct simulation on
all 16,387 sweep snapshots of the first 10^9 steps (byte-identical, `py/check_raysim.py`), and runs 10^14 steps in
170 s.

**The counter.** Seen sweep by sweep, the walls form clusters (the "separators" of the earlier description) between
long blocks of alternating cells:

```
sweep 4,194,304 (step 6.3e13): from the left end, each wall as  gap from the previous wall : its cell  (c/raysim.cpp)
1:0 4:1 9:1 4194337:1 9:1 5:1 1:1 1:1 1048612:0 12:1 1:1 1:1 27:1 19:1 1749197:1 ... and 4,715 more walls
```

- Level 0 (the cluster at the left end) repeats with period 2 sweeps, level 1 (after the first block) with period
  8, level 2 with period 32 sweeps (exactly, from sweeps 19, 108 and 112 on). The left end moves 2 cells a sweep,
  the level-1 cluster 1 cell, the level-2 cluster 3/4, the next walls about 5/8: the first block grows by one cell
  a sweep (it is the sweep count), the second by a quarter.
- Of each 32 sweeps, 22 stay in levels 0 to 2 and 10 are carries that go into the high part: the sweeps whose start
  is the k-th of the period with k = 0, 3, 8, 11, 16, 19, 24, 26, 27, 28 (mod 32). The 22 others are proved in Lean
  for every length of the blocks they cross (`lean/Sweeps.lean`, one theorem per class, e.g. `sweep_7`; generated
  from sweeps 16,001 to 16,032 by `py/sweeps.py`, and the same text comes out of sweeps 8,001 to 8,032).
- The high part, beyond level 2, is irregular: blocks of a few to some 10^5 cells, merging and splitting; its number
  of walls grows slowly (203 at 10^9 steps, 1,035 at 3.9·10^12, 4,730 at 6.3·10^13).

Run: sweep S ends near step 3.6·S², the tape reaches 2S cells left of the start and only some 10^4 to the right.

## Halting

Only B on 1 halts. B is entered only from A on 0 and A only from F on 0 (`enter_B`, `enter_A`), so a halt is a
rightward ray reading `0001` with E on the first 0 (`halt_000`) or `00001` with C on the first 0 (`halt_0000`): a
zero run of 3 or 4 met in the wrong phase. Sweeps write zero runs of 3 all the time behind the ray, but the leftward
ray repairs them; ahead of a rightward ray a run `000` stood only in 3 episodes in 2.5·10^14 steps (sweeps 30, 107
and 96,715), each made the same way: the ray turned back on a `11` directly followed by `00` (C on the second 1,
which it rewrites to 0, leaving `1000`). When the ray comes back, it reads that cell in C (safe: it turns back on
the third 0) if the leftward ray between met no 1-run, because it then retraces the phases of the first ray
exactly; in all three episodes it did. If the leftward ray crossed 1-runs on the way (they move one cell), the
phase can come back as E, and then the machine halts. A brute-force search over small wall configurations finds
such halting contexts (for example a `1111`, `111`, `11` cluster just before the `1100`).

**Random model.** For an ordinary turn of C on a 1 in the run, the next rightward ray reaches that cell in C 65% of
the time and in E 35% (`raysim STEPS 0 stats`, 10^12 steps). Turns with a `00` two cells ahead come at a steady
~10 per doubling of the sweep count, turns on `1100` itself about 0.15 per doubling. So a halt has a chance of about
0.05 per doubling of the sweep count (a factor 4 in steps): the sum diverges, so the model says it halts, but the
median halt is some 14 doublings past the run so far (near 10^22 steps). A hunt with `c/raysim.cpp` to 10^17 steps
(about 4 more doublings past the 10^15-step run, a day of one core) has a chance of roughly 0.2.

**The hunt of 9 December.** `c/raysim_lr.cpp` is `c/raysim.cpp` with checkpoints for `tools/longrun` (state: step
count, head, state, the visited range, its first cell and the wall list; the Fenwick tree is rebuilt on resume, and a
resumed run reproduces a straight 10^12-step run exactly; `py/raysim_lr_verify.py` checks a checkpoint). It ran
(job `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC-hunt-1e17`) to **3,173,163,230,999,250 steps** (29,830,411 sweeps,
tape from -59,660,822 to 308,374) without a halt and **without a fourth turn on `1100`**: the three are still those
of sweeps 30, 107 and 96,715, so over the last 8 doublings of the sweep count the expected 1.2 new ones did not
come (chance about 0.3 under a steady rate). The run also showed why a hunt is costly: the number of walls grows
roughly with the sweep count (6,565 at 2·10^14 steps, 34,555 at 1.3·10^15, 107,872 at 3.2·10^15), and each sweep
crosses most of them, so the simulator fell from 10^14 steps a minute to about 5·10^12. It was stopped there; 10^17
steps would take weeks. The odds row now reads "probably halts, out of reach" (route `neither`).

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the flights `fly_right_E`, `fly_right_F`, `fly_left` for
  any length; the wall rules `wall_11_E` ... `wall_0000_left` (the table above); `enter_A`, `enter_B`, `halt_000`,
  `halt_0000`.
- `lean/Sweeps.lean` (kernel, written by `py/sweeps.py`): the 22 low-level sweep classes `sweep_k`, each for all
  lengths of the blocks it crosses (the step count is linear in them, e.g. `24 * a + 16 * b + 112482`).
- Trusted computation: `c/raysim.cpp` (exact, checked against `c/leftsnaps.c`): no halt in 10^15 steps (15 minutes;
  16,732,401 sweeps, tape from -33,464,802 to 139,039, 33,743 walls, still only the 3 near misses); its checkpointed
  copy `c/raysim_lr.cpp`: no halt in 3.17·10^15 steps, still only the 3 near misses.
- Heuristic: the random model above.

## What is open

Whether it halts. A proof of non-halting would need to show that the `1100` turns never come back in phase E, which
depends on the irregular high part; the local rules allow it. A halt is plausible but not expected soon.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/lean/check.sh
python3 holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/py/rules.py            # rewrites lean/Rules.lean
g++ -O2 -o /tmp/raysim holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/c/raysim.cpp
/tmp/raysim 1000000000 1 | python3 holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/py/sweeps.py 16001 32   # rewrites lean/Sweeps.lean
python3 holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/py/check_raysim.py      # raysim = direct, 10^9 steps
/tmp/raysim 1000000000000000 0 sweeps                                             # 10^15 steps, ~15 min
```

## Deciders tried without success (before the decode)

`bbtools.ctl` with windows K = 2..6 (no closed language without halts), `ngramcps` with widths 2..6, plain and with
`-H 2`, `-H 3`, `-U`; the December screens (best-mode accelerator, globcycle, Quick_Sim, level screen, token
grammars). `tools/c/rleaccel.cpp` (blocks of 4) ran 2.85·10^13 steps without a halt.

ycle and carries as a counter and check it.

## Pages

- [`pages/holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/explainer.html`](../../pages/holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/explainer.html)
- [`pages/holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/proof-status.html`](../../pages/holdouts/1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`](../1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A; it is this table started in state F

<!-- end of related machines -->

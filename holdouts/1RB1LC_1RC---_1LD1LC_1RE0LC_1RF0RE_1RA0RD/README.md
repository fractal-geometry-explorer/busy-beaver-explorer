# 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD

bbchallenge id 78071. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Decoded on 9 December 2026: a ray among mirror walls (see below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1RC | --- |
| C | 1LD | 1LC |
| D | 1RE | 0LC |
| E | 1RF | 0RE |
| F | 1RA | 0RD |

## What it does (decoded 9 December 2026)

**Same table as a decoded machine, one transition apart.** Swap the names of C and D and this table becomes
`1RB1LD_1RD---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, which differs from `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`
(decoded the same day as a ray among mirror walls) in one transition only: B0 is `1RC` here (`1LD` in that
machine, in this machine's names). B0 is reached only after F0 and A0, so only when a rightward ray reads three 0s in a row:
inside the tape that never happens (raysim counter `interiorA0` = 0 to 10^13 steps), so in practice it fires only
at the blank right end of the tape. Its sister holdout `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` *is*
`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` up to renaming, started in another state. The three machines run by the
same ray rules; their runs differ (different words at the walls, a different right end), and the counters they
build differ.

**The ray picture** (this machine's state names). Read cell by cell, the tape alternates `1010...` except at *walls*,
two equal neighbouring cells (runs `00`, `11`, `1111` at sweep starts; `000`, `111`, `11111` in passing). Going
right the head crosses alternating tape in the four-cell cycle E@1, E@0, F@1, D@0, going left in the two-cell cycle
C@0, D@1; both complement every cell they cross. So a stretch of alternating tape is crossed in one *flight*. At a
wall the ray goes through or turns back, according to the wall and the state in which it reads the wall's first
cell (Lean, `lean/Rays.lean`; each rule a finite run with the rest of the tape unknown):

| wall | rightward ray reads its first cell in E | in the other state (F on a 1, D on a 0) | leftward ray |
|---|---|---|---|
| `11`, `111`, `1111`, `11111` | through | back | through |
| `00` | back | through | back |
| `000` | **halts** | back | back |
| `0000` | back (uses B0; 23 steps, where the sister table takes 21) | **halts** | back |
| blank right end | back (`right_end_E`) | back (`right_end_D`) | |

Every sweep starts at the left end, where the head reaches a new cell in C and writes two new cells, and ends
when the ray comes back there. `c/raysim.cpp` runs exactly this picture (flights in O(log n)); it agrees byte for
byte with direct simulation (`c/leftsnaps.c`) on all 16,826 sweep snapshots of the first 10^9 steps
(`py/check_raysim.py`).

**The counter.** Seen sweep by sweep, the walls form clusters between long blocks of alternating cells, and the
block lengths are linear in the sweep count S with dyadic slopes. At sweep 2^20 (step 3.78·10^12), from the left end:

```
block lengths (cells): 1048685  262139  262141  131069  65570  32755  24585  10240  12317  10307  14326  20484 ...
in units of S:          1.0001  0.2500  0.2500  0.1250  0.0625 0.0312 0.0234 0.0098 0.0117 0.0098 0.0137 0.0195 ...
```

- These are the "nearly halving domains" (S, S/4, S/4, S/8, S/16, S/32, ...). Between two doublings of S every
  block of the regular prefix doubles and the wall clusters between them stay the same words: the regular prefix
  covered 4 blocks (1.63 S cells) at S = 2^14, 8 blocks at 2^16, 9 at 2^18, 14 blocks (1.82 S of the 1.99 S cells)
  at 2^20. Beyond it, the last ~0.17 S cells are an irregular mix of short blocks (8,115 walls at 10^13 steps).
- The clusters after the first 1, 2-3, 4 and 5 blocks repeat with period 8, 16, 32 and 128 sweeps (checked on
  sweeps 26,000 to 52,000). Of each 32 sweeps, 26 stay within the first four long blocks; the other 6 (classes 3, 6,
  11, 19, 22, 27 mod 32) are carries into deeper levels. 3/4 of the sweeps pass the first block, 7/16 the second,
  3/16 the third.
- The 26 low sweeps are proved in Lean for every length of the blocks they cross (`lean/Sweeps1.lean` ..
  `Sweeps4.lean`, theorems `sweep_k`, k the class mod 32; the step count is linear in the block counts, e.g.
  `24 * a + 40 * b + 32 * c + 951`).

So this is a binary-like counter whose digits are the wall clusters at the block boundaries: the sweep count S
lives in the length of the first block, and each deeper level advances a quarter or half as fast.
`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` builds the same kind of counter but only its first two levels are
regular; here the regular part keeps deepening.

Run: sweep S ends near step 3.45·S² (sweep 2^23 at step 241,838,916,190,617); the tape reaches 2S cells left of the
start and, on the right, 64,605 cells at 10^13 steps and 311,346 at 2.4·10^14 (the right-end turn writes more here
than in the sister table).

## The low part never stops, whatever stands beyond it (Lean, 24 December 2026)

Take the tape at the start of a sweep k = 0 (mod 16) and cut it a little way into the third block: on the left the first
two blocks, `(1010)^(a+3)` and `(1010)^(b+3)`, with their clusters, on the right n pairs `10` and then **any** tape Y.
`forever` (`lean/Forever.lean`, checked by Lean's kernel, no assumption on Y): if n is at least 11, then either

- the low part goes round for ever, the same again every 16 sweeps with the first block 16 cells and the second 4 cells
  longer, or
- at some arrival at the pairs the ray never comes back: the machine halts further right, or stays there for ever.

The run from blank tape is at the start of this cycle after 196,415 steps (sweep 128, a = 56, b = 3, n = 12;
`run_from_blank`, `lean/FromBlank.lean`, also in the kernel). So if the machine halts, the ray has first been lost beyond
the second cluster (`lost_of_haltsFromBlank`).

The proof is the one written out in the folder of [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](../1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md),
for this machine's table and low part:

1. `cycle16` (`lean/Cycle16.lean`, `lean/Cycle16Glue.lean`, written by `py/cycle16.py`): the 16 sweeps for all a and b, in
   36 pieces. The ray goes over to the pairs 20 times, in the states `EEFEEFFFEFFEEEEEFEEE` (at a fixed cell); if each time
   it comes back as the leftward ray (C, with `00` in front of it), 6 more pairs stand there at the end.
2. A table of 999 claims (`lean/ReturnData.lean`, written by `py/returns.py`; `sound` in `lean/Return.lean`): every way the
   head can come back from a tape of which only the first cells are known. Three pairs left of the arrival point it is
   always the leftward ray, or nothing; an arrival uses up at most 2 pairs.
3. A second table (696 entries) shows that these losses never add up to more than 8 pairs, since the cycle adds 6.

**Deeper cuts** (`py/cuts.py`, computation, not a theorem). Cut the tape of sweep 16,385 into later blocks and let the ray
come back at once from every arrival. The part left of the cut then repeats too, behind each of the first seven blocks
but the first:

| cut in block | period (sweeps) | arrivals in a period | pairs gained |
|---|---|---|---|
| 2 (S/4) | 8 | 13 | 4 |
| 3 (S/4), the theorem above | 16 | 20 | 6 |
| 4 (S/8) | 16 | 13 | 4 |
| 5 (S/16) | 32 | 19 | 6 |
| 6 (S/32) | 128 | 61 | 20 |
| 7 (0.023 S) | 512 | 223 | 72 |

So what stands beyond each block is driven by a fixed periodic word in E and F, with an ever longer period; the
irregular end of the tape is driven by the last of these words. The periods 8, 16, 32 and 128 measured above are these.

## Halting

Only B on 1 halts. B is entered only from A on 0 and A only from F on 0 (`enter_B`, `enter_A`), so a halt is a
rightward ray reading `0001` with E on the first 0 (`halt_000`) or `00001` with D on the first 0 (`halt_0000`). In
the sister table the only way such a zero run came to stand ahead of the ray was a turn of the ray on `1100`
(D on the second 1, rewriting it to 0); the returning ray then halts if it reads that cell in E. Here that turn has
**never happened**: 0 turns on `1100` and 0 near misses (a `000` met in the safe phase) in 2.4·10^14 steps, where
`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` had 2 of each in 10^15.
A difference seen in the statistics: here the distance from a reflection (D turning on a 1) to the next `00` ahead
is never 1, 3, 5, 7 or 9 (only 2, 4, 6, 8 or more than 9; to 10^13 steps), while in the sister run odd distances
are common. Why,
is not known; an even distance does not by itself exclude the `1100` turn (distance 0).

**Random model.** Turns at distance 2 come about 1 per doubling of the sweeps. Taking the sister run's ratio of
distance-0 to distance-2 turns (2 to ~110) gives roughly 0.02 turns on `1100` per doubling, and the 35-38% chance
that the returning ray is in E gives a halt chance of roughly 0.007 per doubling of the sweep count (a factor 4 in
steps). The sum diverges, so the model says it halts eventually, but some 100 doublings away: far out of reach. And
the growing regular part of the counter may well drive the chance per doubling to 0, which the model cannot see.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (kernel, `py/rules.py`): the leftward sweep over `10` in both phases (`d_left`, `c_left`).
- `lean/Rays.lean` (kernel, written by `py/rays.py`): the flights `fly_right_E`, `fly_right_F`, `fly_left` for any
  length; the 19 wall rules `wall_11_E` ... `wall_11111_left` (the table above); the right-end turns
  `right_end_E`, `right_end_D`; `enter_A`, `enter_B`, `halt_000`, `halt_0000`.
- `lean/Sweeps1.lean` .. `Sweeps4.lean` (kernel, written by `py/sweeps.py`): the 26 sweep classes mod 32 that stay
  within the first four long blocks, each for all block lengths.
- `lean/Cycle16.lean`, `lean/Cycle16Glue.lean` (written by `py/cycle16.py`), `lean/Return.lean`, `lean/ReturnData.lean`
  (written by `py/returns.py`), `lean/Forever.lean`, `lean/FromBlank.lean` (written by `py/cycle16.py`), all kernel:
  `forever` and `lost_of_halts` for every tape beyond the second cluster, `run_from_blank` and `lost_of_haltsFromBlank`
  for the run from blank tape from step 196,415 on.
- Trusted computation: `c/raysim.cpp` (exact, checked against `c/leftsnaps.c`): no halt in 2.4·10^14 steps
  (8,388,608 = 2^23 sweeps, step 241,838,916,190,617; tape from -16,777,215 to 311,346; 34,568 walls; about 30 minutes).
- Heuristic: the counter's regular prefix and periods beyond the proved classes, the random model.

## The same question as another holdout (Lean, 25 December 2026)

`RayPair.halts_iff` ([`../ray-pair/`](../ray-pair/README.md), kernel only): this machine halts from blank tape if and only if
[`1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`](../1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/README.md) does. The tables are the same up to names, and after 1,005 and 3,095 steps the two tapes differ
only at the left end, in a way that never shows in how the head comes back.

That machine's folder describes the same run from the other side: the first five blocks as an exact driver, and a chain of four visits that a halt needs.

## What is open

Whether it halts. The macro picture is complete at the level of rules (the ray rules are proved and the simulator
built on them is exact), but the deep part of the counter is not described by a formula, and a proof of non-halting
would need an invariant showing that no zero run `000` is ever met in phase E (nor `0000` in phase D). The absence
of turns on `1100` and the even distances are the leads.

## One core in nine machines (25 December 2026)

Seven transitions of this table, with what the machine does on `0 1` and `0 0 1`, are the same in nine holdouts up to the
names of the states and left/right. Lean (kernel) proves that each follows that core from any tape and halts exactly when
a sweep runs into `0 0 0 1`, as long as it never runs into `0 0 0 0`, the only place where the nine differ. The core, the
list of the nine, and the rules for one doubled cell on alternating ground are in section 7 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

**A halt needs a chain of four visits** (Lean, kernel, `H78071_chain` in `../halving-cascade/lean/NineChain.lean`): from blank tape
the machine can halt only after it has come to `c> 0 1 0 0 R`, then `a> 1 1 1 0 0 R`, then `a> 1 0 0 R`, then `c> 0 0 R`,
with the same tape `R` behind, which contains a 1. This does not decide the machine.

## Reproduce

```sh
python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/rays.py            # rewrites lean/Rays.lean
python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/cycle16.py         # rewrites lean/Cycle16.lean, Cycle16Glue.lean, FromBlank.lean
python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/returns.py         # rewrites lean/ReturnData.lean
g++ -O2 -o /tmp/raysim holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/c/raysim.cpp
/tmp/raysim 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD 1100000000 1 | head -16032 | python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/sweeps.py 16001 32   # rewrites lean/Sweeps1..4.lean
python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/check_raysim.py      # raysim = direct, 10^9 steps
/tmp/raysim 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD 250000000000000 0 sweeps    # 2.5·10^14 steps (~30 min), the walls every 2^j sweeps
/tmp/raysim 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD 10000000000000 0 stats      # reflections by distance to the next 00
```

## The signal tidies itself (27 December 2026)

A wall learns only the word of phases in which the heads arrive, and hands on a word to its right. In the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, which has the same core, every 19 walls or so halve the number of
places where that word falls out of its rhythm of threes, and it consists more and more of stretches of `bbbaaabbbaaa…`. Lean proves (kernel only) that such a tidy signal moves a row of walls, however many, four cells to the left per period and changes nothing else, so the machine cannot halt while the signal is tidy (`H78071_tidy`, `holdouts/halving-cascade/lean/TidyNine.lean`). A second theorem (`holdouts/halving-cascade/lean/Charge.lean`, kernel only) sets a limit: the number of `b` less the number of `a`, modulo 3, passes every row of walls, so an irregular place that carries such a charge is never tidied away by walls. What stays open is whether the irregular places that get through can halt it. Details: `holdouts/halving-cascade/README.md`, sections 15 and 16.

## Pages

- [`pages/holdouts/halving-cascade/tidy-signal.html`](../../pages/holdouts/halving-cascade/tidy-signal.html)
- [`pages/holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/explainer.html`](../../pages/holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/explainer.html)
- [`pages/holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/proof-status.html`](../../pages/holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/lean/check.sh
python3 holdouts/1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/py/check_raysim.py
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other's, even up to a shift of the tape. But the tapes come to agree except at the left end, and it is proved that the two halt together or not at all (Lean: `RayPair.halts_iff`, `holdouts/ray-pair/lean/Pair.lean`). So these two are one halting question.

- [`1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`](../1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B; it is this table started in state E

<!-- end of related machines -->

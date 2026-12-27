# 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF

bbchallenge id 173888. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Decoded on 9 December 2026: a ray among mirror walls (see below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RD |
| B | 1RC | 1LE |
| C | 1LD | --- |
| D | 1RF | 0LE |
| E | 1LD | 1LE |
| F | 1RA | 0RF |

## What it does (decoded 9 December 2026)

**The same table as a decoded machine.** Renaming this machine's states A..F as F, A, B, C, D, E turns its table
into exactly `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, decoded the same day as a ray among mirror walls (see the
related machines below). So this run is that table started in its state F, and every rule of that decode holds
here word for word, with the states renamed. The runs are different: no configuration of one occurs in the other
in the first 10^7 steps (`holdouts/related.py`), and their left-end clusters are different words at every sweep
looked at (to 10^13 steps), so the two counters below differ. `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`, of the
same batch, is the same table with one transition changed (B0, fired only at the right end) and runs by the same
rules too.

**The ray picture** (this machine's state names). The tape alternates `1010...` except at *walls*, two equal
neighbouring cells. Going right the head crosses alternating tape in the four-cell cycle F@1, F@0, A@1, D@0, going
left in the two-cell cycle E@0, D@1; both complement every cell they cross. At a wall the ray goes through or
turns back, according to the wall and the state in which it reads the wall's first cell (Lean, `lean/Rays.lean`):

| wall | rightward ray reads its first cell in F | in the other state (A on a 1, D on a 0) | leftward ray |
|---|---|---|---|
| `11`, `111`, `1111`, `11111` | through | back | through |
| `00` | back | through | back |
| `000` | **halts** | back | back |
| `0000` | back | **halts** | back |
| blank right end | back (`right_end_F`) | back (`right_end_D`) | |

Every sweep starts at the left end, where the head reaches a new cell in E and writes two new cells, and ends when
the ray comes back there. `c/raysim.cpp` runs exactly this picture; it agrees byte for byte with direct simulation
on all 16,597 sweep snapshots of the first 10^9 steps (`py/check_raysim.py`).

**The counter.** The walls form clusters between long blocks of alternating cells. At sweep 2^20 (step 3.93·10^12):

```
walls from the left end, as gap : cell   (c/raysim.cpp ... sweeps)
11:0 1048617:0 9:0 4:1 262159:1 38:0 120:1 15:1 408601:1 12201:1 31807:1 5581:1 17955:1 1:1 1:1 5683:1 50109:1 ...
```

- Two regular levels: the first block is S cells (S = the sweep count), the second S/4; the cluster after the
  first block repeats with period 8 sweeps, the one after the second with period 32. 18 of each 32 sweeps stay
  within these two blocks and are proved in Lean for all block lengths (`lean/Sweeps.lean`, `sweep_k` for k the
  class mod 32); the other 14 are carries into the high part.
- The high part (the last ~0.75 S cells) is irregular: blocks of a few to some 10^5 cells, merging and splitting
  (the third block was 0.25 S, 0.41 S, 0.39 S at sweeps 2^18, 2^19, 2^20). Same shape as the decoded table's run
  from its own start, which has three regular levels (periods 2, 8, 32) instead of two.
- The "domains that shrink by halves" of the earlier description are these blocks: S, S/4, then the high part.

Run: sweep S ends near step 3.6·S²; the tape reaches 2S cells left of the start and, on the right, 22,180 cells at
10^13 steps and 134,420 at 10^15.

## The low part never stops, whatever stands beyond it (Lean, 24 December 2026)

Take the tape at the start of a sweep k = 0 (mod 16) and cut it a little way into the third block: on the left the two
regular blocks, `(1010)^(a+3)` and `(1010)^(b+3)`, with their clusters, on the right n pairs `10` and then **any** tape Y.
`forever` (`lean/Forever.lean`, checked by Lean's kernel, no assumption on Y): if n is at least 11, then either

- the low part goes round for ever, the same again every 16 sweeps with the first block 16 cells and the second 4 cells
  longer, or
- at some arrival at the pairs the ray never comes back: the machine halts further right, or stays there for ever.

The run from blank tape is at the start of this cycle after 129,631 steps (sweep 128, a = 39, b = 8, n = 12;
`run_from_blank`, `lean/FromBlank.lean`, also in the kernel). So if the machine halts, the ray has first been lost beyond
the second cluster (`lost_of_haltsFromBlank`).

The proof is the one written out in the folder of [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](../1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md),
the same table with other state names, for this run's own low part:

1. `cycle16` (`lean/Cycle16.lean`, `lean/Cycle16Glue.lean`, written by `py/cycle16.py`): the 16 sweeps for all a and b, in
   36 pieces. The ray goes over to the pairs 20 times, in the states `FFAFFAAAFAAFFFFFAFFF` (at a fixed cell); if each time
   it comes back as the leftward ray (E, with `00` in front of it), 6 more pairs stand there at the end.
2. A table of 1,063 claims (`lean/ReturnData.lean`, written by `py/returns.py`; `sound` in `lean/Return.lean`): every way
   the head can come back from a tape of which only the first cells are known. Three pairs left of the arrival point it is
   always the leftward ray, or nothing; an arrival uses up at most 2 pairs.
3. A second table (719 entries) shows that these losses never add up to more than 8 pairs, since the cycle adds 6.

What remains open is only what happens beyond: a tape that sees the ray come in F or A, again and again, in an order
fixed by the 20 letters and the length of the third block. The theorem says nothing about the chance of a halt out there.

## Halting

Only C on 1 halts. C is entered only from B on 0 and B only from A on 0 (`enter_C`, `enter_B`), so a halt is a
rightward ray reading `0001` with F on the first 0 (`halt_000`) or `00001` with D on the first 0 (`halt_0000`).
As in the decoded table, a zero run `000` comes to stand ahead of the ray only after the ray turns back on `1100`
(D on the second 1, rewriting it to 0). When the ray comes back it reads that cell in D (safe: it turns back on
the third 0) or in F (halt). Turns on `1100` so far: 2 in 10^15 steps (sweeps 62 and 25,747), each followed by a
`000` met in the safe phase.

**Random model** (the decoded table's, with this run's counts). For an ordinary turn of D on a 1, the next
rightward ray reaches that cell in F 35% of the time (`raysim ... stats`, 10^13 steps). Turns on `1100` come about
0.08 (2 in 24 doublings, none since sweep 25,747) per doubling of the sweep count, so a halt has a chance of about 0.03 per doubling of the sweeps (a factor
4 in steps). The sum diverges, so the model says it halts, but the median halt is far past the run so far; a hunt
with `c/raysim.cpp` to 10^17 steps (about 3 more doublings of the sweeps, a day or two of one core) has a chance of
roughly 0.1.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (kernel, `py/rules.py`): the leftward sweep over `10` in both phases (`d_left`, `e_left`).
- `lean/Rays.lean` (kernel, written by `py/rays.py`): the flights `fly_right_F`, `fly_right_A`, `fly_left` for any
  length; the 19 wall rules `wall_11_F` ... `wall_11111_left` (the table above); `right_end_F`, `right_end_D`;
  `enter_B`, `enter_C`, `halt_000`, `halt_0000`.
- `lean/Sweeps.lean` (kernel, written by `py/sweeps.py`): the 18 sweep classes mod 32 that stay within the first two
  long blocks, each for all block lengths.
- `lean/Cycle16.lean`, `lean/Cycle16Glue.lean` (written by `py/cycle16.py`), `lean/Return.lean`, `lean/ReturnData.lean`
  (written by `py/returns.py`), `lean/Forever.lean`, `lean/FromBlank.lean` (written by `py/cycle16.py`), all kernel:
  `forever` and `lost_of_halts` for every tape beyond the second cluster, `run_from_blank` and `lost_of_haltsFromBlank`
  for the run from blank tape from step 129,631 on.
- Trusted computation: `c/raysim.cpp` (exact, checked against `c/leftsnaps.c`): no halt in 10^15 steps
  (16,739,224 sweeps, tape from -33,478,448 to 134,420, 39,130 walls; 18 minutes).
- Heuristic: the periods beyond the proved classes, the random model.

## What is open

Whether it halts. A non-halting proof would have to show that turns on `1100` always come back in the safe phase,
which depends on the irregular high part; the local rules allow the unsafe return. The low part is
settled (`forever`): it can only fail to go round if the ray is lost beyond it. A halt is plausible but far.

## One core in nine machines (25 December 2026)

Seven transitions of this table, with what the machine does on `0 1` and `0 0 1`, are the same in nine holdouts up to the
names of the states and left/right. Lean (kernel) proves that each follows that core from any tape and halts exactly when
a sweep runs into `0 0 0 1`, as long as it never runs into `0 0 0 0`, the only place where the nine differ. The core, the
list of the nine, and the rules for one doubled cell on alternating ground are in section 7 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

**A halt needs a chain of four visits** (Lean, kernel, `H173888_chain` in `../halving-cascade/lean/NineChain.lean`): from blank tape
the machine can halt only after it has come to `c> 0 1 0 0 R`, then `a> 1 1 1 0 0 R`, then `a> 1 0 0 R`, then `c> 0 0 R`,
with the same tape `R` behind, which contains a 1. This does not decide the machine.

## Reproduce

```sh
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/rays.py            # rewrites lean/Rays.lean
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/cycle16.py         # rewrites lean/Cycle16.lean, Cycle16Glue.lean, FromBlank.lean
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/returns.py         # rewrites lean/ReturnData.lean
g++ -O2 -o /tmp/raysim holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/c/raysim.cpp
/tmp/raysim 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF 1100000000 1 | head -16032 | python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/sweeps.py 16001 32   # rewrites lean/Sweeps.lean
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/check_raysim.py      # raysim = direct, 10^9 steps
/tmp/raysim 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF 1000000000000000 0 sweeps   # 10^15 steps, the walls every 2^j sweeps
```

## The signal tidies itself (27 December 2026)

A wall learns only the word of phases in which the heads arrive, and hands on a word to its right. In the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, which has the same core, every 19 walls or so halve the number of
places where that word falls out of its rhythm of threes, and it consists more and more of stretches of `bbbaaabbbaaa…`. Lean proves (kernel only) that such a tidy signal moves a row of walls, however many, four cells to the left per period and changes nothing else, so the machine cannot halt while the signal is tidy (`H173888_tidy`, `holdouts/halving-cascade/lean/TidyNine.lean`). A second theorem (`holdouts/halving-cascade/lean/Charge.lean`, kernel only) sets a limit: the number of `b` less the number of `a`, modulo 3, passes every row of walls, so an irregular place that carries such a charge is never tidied away by walls. What stays open is whether the irregular places that get through can halt it. A new simulator built on this went to 2^32.6 sweeps, about 1.5·10^20 steps, without a halt (C++, unproved). Details: `holdouts/halving-cascade/README.md`, sections 15 and 16.

## Pages

- [`pages/holdouts/halving-cascade/tidy-signal.html`](../../pages/holdouts/halving-cascade/tidy-signal.html)
- [`pages/holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/explainer.html`](../../pages/holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/explainer.html)
- [`pages/holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/proof-status.html`](../../pages/holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/lean/check.sh
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/check_raysim.py
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](../1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

<!-- end of related machines -->

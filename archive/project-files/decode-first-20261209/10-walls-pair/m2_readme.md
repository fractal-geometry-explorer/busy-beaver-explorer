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

Run: sweep S ends near step 3.6·S², the tape reaches 2S cells left of the start and some 10^4 to the right.

## Halting

Only C on 1 halts. C is entered only from B on 0 and B only from A on 0 (`enter_C`, `enter_B`), so a halt is a
rightward ray reading `0001` with F on the first 0 (`halt_000`) or `00001` with D on the first 0 (`halt_0000`).
As in the decoded table, a zero run `000` comes to stand ahead of the ray only after the ray turns back on `1100`
(D on the second 1, rewriting it to 0). When the ray comes back it reads that cell in D (safe: it turns back on
the third 0) or in F (halt). Turns on `1100` so far: NEAR2 in 10^15 steps (sweeps NEARSWEEPS2), each followed by a
`000` met in the safe phase.

**Random model** (the decoded table's, with this run's counts). For an ordinary turn of D on a 1, the next
rightward ray reaches that cell in F 35% of the time (`raysim ... stats`, 10^13 steps). Turns on `1100` come about
RATE2 per doubling of the sweep count, so a halt has a chance of about HALT2 per doubling of the sweeps (a factor
4 in steps). The sum diverges, so the model says it halts, but the median halt is far past the run so far; a hunt
with `c/raysim.cpp` to 10^17 steps (about 3 more doublings of the sweeps, a day or two of one core) has a chance of
roughly HUNT2.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (kernel, `py/rules.py`): the leftward sweep over `10` in both phases (`d_left`, `e_left`).
- `lean/Rays.lean` (kernel, written by `py/rays.py`): the flights `fly_right_F`, `fly_right_A`, `fly_left` for any
  length; the 19 wall rules `wall_11_F` ... `wall_11111_left` (the table above); `right_end_F`, `right_end_D`;
  `enter_B`, `enter_C`, `halt_000`, `halt_0000`.
- `lean/Sweeps.lean` (kernel, written by `py/sweeps.py`): the 18 sweep classes mod 32 that stay within the first two
  long blocks, each for all block lengths.
- Trusted computation: `c/raysim.cpp` (exact, checked against `c/leftsnaps.c`): no halt in 10^15 steps
  (NSWEEPS2 sweeps, tape from LO2 to HI2, WALLS2).
- Heuristic: the periods beyond the proved classes, the random model.

## What is open

Whether it halts. A non-halting proof would have to show that turns on `1100` always come back in the safe phase,
which depends on the irregular high part; the local rules allow the unsafe return. A halt is plausible but far.

## Reproduce

```sh
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/rays.py            # rewrites lean/Rays.lean
g++ -O2 -o /tmp/raysim holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/c/raysim.cpp
/tmp/raysim 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF 1100000000 1 | head -16032 | python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/sweeps.py 16001 32   # rewrites lean/Sweeps.lean
python3 holdouts/1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/py/check_raysim.py      # raysim = direct, 10^9 steps
/tmp/raysim 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF 1000000000000000 0 sweeps   # 10^15 steps, the walls every 2^j sweeps
```


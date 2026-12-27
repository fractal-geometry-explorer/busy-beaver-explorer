# 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE

bbchallenge id 105737. Its tape is a chain of long alternating blocks separated by single 1s; blocks are halved, one half merging into the next block, until one block is left, and then it is split again.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | 0LE |
| C | 1RA | 0LB |
| D | 1RB | --- |
| E | 0LF | 0RC |
| F | 0RA | 1LE |

## It runs a well-studied table from another state (26 December 2026)

**The machine halts from blank tape if and only if the table of `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` halts from blank tape started in
state C** (Lean, kernel: `m1_halts_iff` in [`bb6-holdout/lean/BB6/Starts.lean`](../../bb6-holdout/lean/BB6/Starts.lean)). The two tables differ in one entry only, and there the states C and D of that table do the same, because the next cell is always a 0. The two runs go step for step, in the mirror.

That machine has its own folder, [`bb6-holdout/`](../../bb6-holdout/README.md), and almost everything there is about the table,
not about its start:

- **The rule.** The tape is stripes `1010...` with a few marks in them: a gap `000`, markers `11`, walls `00` and blocks `111`.
  The gap travels right once per round and halves the distance to the next marker. All the rules are Lean theorems. This is the
  halving and merging of blocks described on this page.
- **Clean tapes.** Again and again the tape is one gap and one marker at the end, so one number, the width W. From blank tape this machine is
  there first with W = 6, at step 14.
- **What a halt needs** (Lean, kernel: `m1_halt_clean`, `bb6-holdout/lean/thm/OtherStarts.lean`): the run first reaches a clean tape with
  W at least 65,544, W = 0 mod 6, and W/2 in one of the classes that the tree of `bb6-holdout` leaves open at every depth, and
  halts from there. At 36 binary digits those classes are 2.9 in 100,000 of all W/2 (evaluated there for W from 2^20 on).
- **No halt in the first 5*10^36 steps** (Lean, `native_decide`: `m1_no_halt_far`, `bb6-holdout/lean/thm/StartStepsFar.lean`; 27 December
  2026): every clean tape from width 512 to 2^45 leads to a wider one at most 1000 cells wider, and a clean tape of width W costs at
  least about 3W²/8 steps. By the kernel alone 7·10^12 steps (width 2^18, `m1_no_halt_kernel`).
- **No halt before the tape is 2^65 cells wide, about 10^57 steps** (trusted computation): the exhaustive check of `bb6-holdout` took every
  clean tape below 2^65 to a wider one without a halt, whichever run it belongs to. The number of steps is an estimate, 0.0224 W^3.
- **Its own run followed by the rule** (trusted): no halt to W = 274,877,906,952 (2^38, about 5·10^32 steps), 15,152,773,807 clean
  tapes, 77,075,018,896 rounds. Against the plain machine, every round start agrees in 10^10 steps.

**Three machines, three runs that never meet.** The table started in state A is `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` itself, in state B it is
`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`, in state C it is `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`. The number of 1s plus a weight for the state
never changes mod 3, and it differs for the three starts, so no tape of one run ever occurs in another, not even shifted
(`starts_never_meet`). The widths of clean tapes are 4, 2 and 0 mod 6. So these are three separate halting questions about one
rule, and a proof that no clean tape leads to a halt would settle all three.

**Odds.** The estimate for the partner is about 10^-32 or less for a halt beyond 2^59, and nothing in it depends on the start, so it is
taken over here. It rests on measured frequencies, not on a proof.

```sh
bb6-holdout/lean/check_starts.sh                       # Lean, about a minute (LEAN=, LEANLIB= as in check.sh)
bb6-holdout/lean/check_steps.sh --far                  # Lean, 5*10^36 steps, about 40 minutes (without --far: 10^29, 5 minutes)
cd bb6-holdout/blankrun && gcc -O3 -march=native -o cells cells.c && ./cells 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE E -1 6 10000000000
gcc -O3 -march=native -o three three.c && ./three 274877906944 C     # about half an hour
```

## What it does

Stop the run when the head reaches a new cell (`a = 10`):

    96,586,116  C>0 a 0 a^610 0^2 1 a^202 1          (left end)
    97,150,995  F>0^2 a^306 0^2 1 a^305 1 a^202 1    (left end)
    97,437,314  1 a^308 1 a^305 1 a^202 1 A>0        (right end)
    97,500,752  1 a^308 1 a^406 0 a^102 1 A>0        (right end)
    97,534,323  C>0 a 0 a^307 0^2 a^509 1            (left end)
    97,681,430  0 a^154 0 a^664 1 A>0                (right end)
    99,010,412  C>0 a^820 1                          (left end)
    99,015,341  C>0 a 0 a^819 0^2 1                  (left end)

A chain of alternating blocks: a block is split in two (610 -> 306 + 305), blocks are halved with the other half merging
into a neighbour (202 -> 102 while 305 -> 406), until one block (820) is left and is split again.

## Halting

D1 halts; D is entered only from A1 (`1RD`), so a halt needs `A>1 1`. In the first 10^8 steps D was entered
106,974 times, always on a 0 (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Blocks.lean`, kernel): halts iff the block map reaches a critical frame (section below). C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^12 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.335; right: power,
exponent 0.335). After 1,000,000,000 steps: 3,565 cells visited (1,269 left of the
start, 1,617 right), 1,782 ones.

- left, step 978,301,074: `C>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 997,994,516: `C>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 971,233,462: `1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 990,594,758: `1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `



## The block map (Lean, 5 Dec 2026)

`lean/Blocks.lean` (kernel; pieces in `lean/BPieces.lean`, both generated by `py/blockmap.py lean`). Write the tape
as blocks of 1s, each followed by one 0 (`0 0` holds an empty block). A frame is a state and the block lists left
and right of the head, so every configuration is a frame. `next` runs the machine until the head first needs a cell
beyond the first block of either side: a table of 59 cases on (state, first left block, first right block), each a
symbolic run valid for all block lengths in its range (`next_sound`). It is undefined exactly at these critical
frames, from which the machine halts within the window (`next_none_iff`, `none_halts`):

* `A` with l0 ≥ 0, r0 ≥ 2  (`L 0 (1)^a A> (1)^b+2 0 R`)
* `B` with l0 ≥ 1, r0 ≥ 3  (`L 0 (1)^a+1 B> (1)^b+3 0 R`)
* `C` with l0 ≥ 2, r0 ≥ 4  (`L 0 (1)^a+2 C> (1)^b+4 0 R`)
* `D` with l0 ≥ 0, r0 ≥ 1  (`L 0 (1)^a D> (1)^b+1 0 R`)
* `E` with l0 = 0, r0 ≥ 5  (`L 0 E> (1)^b+5 0 R`)
* `E` with l0 ≥ 3, r0 ≥ 5  (`L 0 (1)^a+3 E> (1)^b+5 0 R`)
* `F` with l0 = 1, r0 ≥ 4  (`L 0 1 F> (1)^b+4 0 R`)
* `F` with l0 ≥ 4, r0 ≥ 4  (`L 0 (1)^a+4 F> (1)^b+4 0 R`)

**`halts_iff_critical`: the machine halts from blank tape iff the orbit of `A [] []` under `next` reaches a critical
frame.** This is a reduction, not a decision. `frames_100000000` (native_decide): no critical frame in the first
10^8 frames. `c/blockrun.c`: none in the first 10^10 frames (3.0·10^10 machine steps: blocks of 1s here are at most 3 long, so the map moves about three cells a frame).

## One table, two starts (25 December 2026)

Started in state C (not A), the table of `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` follows this machine's run in the mirror, except for a few extra steps where the tables differ. This is an observation: no exception in 10^8 steps, no proof.

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## Pages

- [`pages/holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/explainer.html`](../../pages/holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/explainer.html)
- [`pages/holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/proof-status.html`](../../pages/holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/proof-status.html)



## Check

```sh
python3 holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/py/blockmap.py check 2000000
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/lean/check.sh
gcc -O2 -o mrun holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/c/mrun.c && ./mrun 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE 16 1000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/c/sstat.c && ./sstat 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE 100000000
```

## Later

- Find the exact split, halve and merge rules: a map on lists of block lengths.
- Then whether A can meet `A>1 1`.

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 2, runs from blank tape without a halt to 6.13·10^14 machine steps (exact; tape:
302,520 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(18,425,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE 2 1000000000000000 run.ck 300`.

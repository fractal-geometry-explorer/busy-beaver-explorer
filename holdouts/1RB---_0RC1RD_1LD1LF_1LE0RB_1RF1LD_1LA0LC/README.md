# 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC

bbchallenge id 2968, group G08 (two-sided square-root growth). Whether it halts from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 1RD |
| C | 1LD | 1LF |
| D | 1LE | 0RB |
| E | 1RF | 1LD |
| F | 1LA | 0LC |

## What it does

A chaotic two-sided bouncer. The head sweeps across the whole tape and back; the tape is blocks of 1s separated by
single 0s, and each sweep re-encodes the blocks it crosses:

- moving right, B and D turn each pair `1 1` into `1 0` (`B> 1 1 1 1` -> `1 0 1 0 B>`), so solid blocks become
  alternating stretches;
- moving left, F and C do the same to solid blocks (`1 1 1 1 F>1` -> `F>1 1 0 1 0`), while D and E fill alternating
  stretches back into solid 1s (`0 1 0 1 D>0` -> `D>0 1 1 1 1`);
- where the two kinds meet the head zig-zags for a few cells, and the block lengths change there.

The block lengths after a sweep are an exact function of those before, worked out in "One sweep as a map on blocks" below;
the lengths themselves look random. At every sweep end in the run every interior block of 1s is odd and every interior
run of 0s has length 1.

## How it would halt

The only halting transition is A1. A is entered only from F0, so the machine halts exactly at `1 F>0` (F reads a 0
with a 1 on its left). F is entered from C1 and E0; the short ways in are `1 B>0 1` (B meets an isolated 0, halt 4
steps later) and `E>0 0` (halt 3 steps later). In the run F reads a 0 millions of times, but always with a 0 to its
left.

## What is established

- **Kernel** (`lean/Halt.lean`): `halt_A`, `halt_F`, `halt_B`, `halt_E` (each pattern halts, for any surrounding tape),
  `enter_A`, `enter_F` (the only ways into A and F).
- **Kernel** (`lean/Rules.lean`): the sweep rules `bsweep`, `fsweep`, `dfill`, `efill` for any n.
- **Kernel / native** (`lean/Blank.lean`): the halting configurations; no halt in 10^4 steps (kernel), 10^7 (native).
- **Trusted** (C): no halt in 10^11 steps (`c/longrun.c`); odd blocks and isolated 0s at every sweep end up to
  10<sup>9</sup> steps (`c/runhist.c`); F reads only paired 0s in 10^8 steps (`c/trfreq.c`).
- **Failed**: window CTL (K <= 7), n-gram CPS (`tools/c/ngramcps.c`): plain at widths 4, 6, 8, and with LRU history (`-U`) or fixed history 2 and 4
  (`-H`) at widths 3 to 9, all UNKNOWN or over the configuration limit; also `-U` at widths 10 and 12 and `-H 2` at width 10: UNKNOWN.

## Open, and next steps

The question is open. The exact map on block lengths is known and proved (next section). What is left is to show that its
stack never runs empty on the real run. No bound of the form "a reserve of at least k is safe" can do it, because for every
reserve there is a tape that halts; a proof has to bound how far the blocks inside the word can draw the stack down.

## One sweep as a map on blocks (25 December 2026)

Write a tape `A>0 1 1 0 w`, blank on its left, as the list `w` of its odd blocks of 1s (single 0s between them). The
row of single 1s at the right end, `T` of them, is the **reserve**. One full sweep, right and back, is this map:

1. **Right.** Reading `w` without the reserve from the left, a row of `n` single 1s before a block becomes one block
   `2n + 3`, and a block `2m + 1` (`m >= 1`) becomes `m - 1` single 1s.
2. **Left.** A stack starts with `T + 2` single 1s. The blocks of step 1 are read from the right. The first one, `2q + 1`,
   takes the top `q + 1` stack entries `b` away and puts back one block `2q + 2 + sum (b + 1)`; the next one lowers the top
   entry by 1 and puts `q + 1` single 1s on it; and so on in turn. If the last block read was a merging one, the top entry
   gets 1 more. The stack, read from the top, is the next `w`.

- **Kernel** (`lean/Blocks.lean`), for every word: `sweep_run` (if the stack does not run empty, the machine goes from `w` to
  the next `w`); `init_w0` (the run from blank tape reaches the word `1 1 7 7 7 1` at step 603); `not_halts_of_iter`: **if
  the stack never runs empty from that word, the machine never halts**; `bad_halts`: for every `T` the word
  `3 1^(T+2) 3 1^T` halts within one sweep, so no size of reserve is safe by itself.
- An empty stack need not halt. In `py/blocks.py`, 588 of 20,000 random words empty it: 112 halt, and 476 go on, often to a
  tape outside the odd-block form. The other 19,412 agree with the machine cell by cell, as the theorem says.
- **Trusted** (`c/blocks.cpp`): in the first 256,000 sweeps from that word the stack never runs empty. The reserve grows by about
  one every two sweeps and is 125,709 at the end. Within a sweep the stack never goes more than 11 below its starting size.
  Number of sweeps by greatest dip: 1: 138,982, 2: 106,425, 3: 8,738, 4: 1,296, 5: 363, 6: 143, 7: 43, 8: 7, 10: 1, 11: 2.
- **Heuristic**: large dips are rare (10 of these sweeps dip by 8 or more), while the reserve keeps growing. If that
  goes on, the chance of a halt later on is below 10^-1000. This is a model, not a proof.

## Is there a fixed limit on the blocks? (26 December 2026)

No limit shows. The Lean proof for `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` works by a finite search over what
stands next to the stack, and that search needs a fixed limit on the lengths there. Here the block map was run for
32,000 sweeps (`c/block_growth.cpp`, trusted C): the largest block reaches 21, 55, 87, 157, 209, 247 and 285 at sweeps
1, 7, 56, 351, 3,057, 13,829 and 26,122, and rows of blocks 1 reach length 22. So that search cannot finish here as it stands.
In the same run the deepest dip of the stack was 7 and the reserve grew like half the number of sweeps, so a halt
looks unlikely (measured, not proved).

## Files

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | generated: the machine, bounded runs |
| `lean/Halt.lean` | how a halt comes about (kernel) |
| `lean/Rules.lean` | the sweep rules (kernel, written by `bbtools.symtm.prove`) |
| `lean/Blocks.lean` | one sweep as a map on blocks; never halts if its stack never empties; a halting family (kernel) |
| `c/blocks.cpp`, `py/blocks.py` | the block map run fast; the map against the machine, random words, the halting family |
| `c/longrun.c`, `c/runhist.c`, `c/trfreq.c` | long run, run-length histogram at sweep ends, transition counts |

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 24 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 1 two left, 0 left, 1 under the head; E with 0 under the head, 0 right.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/lean/check.sh
cd holdouts/1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/c
gcc -O2 -o longrun longrun.c && ./longrun 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC 100000000000
gcc -O2 -o runhist runhist.c && ./runhist 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC 10000000000
```

## Exact long run (stack family "halving", December 2026)

`c/chunkrun.c` runs the machine exactly with 16-cell chunks whose transitions (state, entry side, content) are
computed once by single steps and memoised: about 1.5·10^9 steps a second, ten times `tools/c/tmrun.c`. It agrees
with its own single-step mode (`PLAIN=1`, same tape hash after 1,234,567,891 steps) on this machine and the seven
other sweeping machines of the family. **No halt in the first 160,000,000,013 steps** (trusted; 370,179 ones,
tape hash 8791eb6ade1b0172). The run is registered as the longrun job `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC-chunkrun-1e13` (to 10^13 steps, checkpointed;
`python3 /mnt/project-files/tools/longrun/longrun.py run 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC-chunkrun-1e13 --who ...`).

```sh
gcc -O2 -o chunkrun holdouts/1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/c/chunkrun.c && ./chunkrun 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC 160000000013 1e10
```

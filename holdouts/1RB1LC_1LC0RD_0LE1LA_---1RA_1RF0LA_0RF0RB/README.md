# 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB

bbchallenge id 96840. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1LC | 0RD |
| C | 0LE | 1LA |
| D | --- | 1RA |
| E | 1RF | 0LA |
| F | 0RF | 0RB |

Blocks of 1s separated by gaps of one or two 0s. A single 0 (a *hole*) travels right through a block, the head comes
back, and what happens next depends on the parity of the block it crossed. The machine is an exact map with ten cases on
lists of block lengths, and it halts if and only if the orbit of the empty list ends (Lean). A halt can only be prepared
in a round that starts with a first block of 1, 3 or 5 (Lean). From blank tape the last such round among the first
499,245 is round 5, and by then the tape has about 10^26371 cells. No proof either way is known.

## What it does

The tape is always a row of blocks of 1s. Blocks left of the head are separated by a single 0, blocks right of the
head by `00`; the right end of the tape counts as `00`. Every time a hole reaches the right end of a block, three 1s
are added to the front of the next block on the right (or a new block `111` is made at the right end of the tape):
this is the only way the tape grows on the right, two cells at a time.

1. **Travelling hole** (`walk`, Lean). `A> 0 1 1 1 -> 1 A> 0 1 1` in five steps: the 0 under the head moves one cell
   right. It runs to the end of the block.
2. **Sweep at a 00 gap** (`e_g2`, `g2_odd`, `sweep`, Lean). With the head in state E on a gap,
   `1^x E> 00 1^y 00 R` and y odd, y >= 5, one 1 goes left, the hole crosses the rest, and the head is back at the
   gap: `1^(x+1) E> 00 1^(y-4) 00 111 R`. The middle block loses four 1s per sweep: one to the left, three to the
   right.
3. **End of a sweep run.** y = 1: the 1 and the next block merge, `1^x E> 00 1 00 1^z -> 1^(x+2) E> 00 1^(z+1)`
   (`e_one`, Lean). y = 3: the left block is closed off by a single 0 and the three 1s join the next block,
   `1^x E> 00 111 00 1^z -> 1^(x+1) 0 E> 00 1^(z+3)` (`e_three`, Lean; `end3` when the next block is the blank end).
4. **Even blocks: the merge.** If the block the hole crossed is even, the head does not stop at the `00` gap: it
   comes back on the second 0 of the gap (`0 A> 0 1^n`), the hole travels again (n - 2, three more 1s on the right),
   and the head ends on the single 0 between the block and its left neighbour, `1^x A> 0 1^n`. Now the hole merges the
   two blocks into one of x + n - 2 and the head walks left across it. If x + n is even it stops on the next single 0
   and merges again; if x + n is odd it goes on to the left end of the tape, turning every single 0 into `00` and
   taking one 1 off each block it passes (simulation).
5. **Left end.** At the left end of the tape, `A> 0 1^a 00 1^b`, the first block is emptied two 1s at a time into the
   second, three for two (`left`, Lean): a factor 3/2. When it is empty the head starts sweeping from the left,
   `A> 000 1^n 00 ...`, a *round start*.

Round starts from blank tape (step, tape): 5,241 `1^27 00 1^21`; 34,599 `1^137 00 1^3`; 127,627 `1^233 00 1^3`;
1,669,069 `1^737 00 1^3`; 3,292,853 `1^1121 00 1^3`; 7,014,825 `1^1697 00 1^3`; 16,118,863 `1^2567 00 1^3`; …
There are 15,707 round starts in the first 10^2000 steps; 3,497 of them have a single block, and at most 23 runs of
equal cells are on the tape at any record. A long stretch of single-block rounds multiplies n by 3/2 each time
(6186294186981, 9279441280491, 13919161920747, …); in between the tape breaks into several blocks whose sizes depend
on residues mod 2 and mod 4 of the block lengths.

The left side of the tape holds the blocks and grows with them (a round of block size n costs about n^2 steps: the
sqrt side). The right end moves two cells each time a hole reaches it (the log side).

## The block map (Lean, `lean/BlockMap.lean`)

Write `[a, b, c, ...]` for the tape `1^a 0 1^b 0 1^c 0 ...` read away from the head, so a gap `00` is an empty block. A
frame is a state and the lists `L`, `R` on the two sides; in A, C and E the head is on a 0 between them, in F on the first
cell of `R`. Missing blocks count as 0, and `land v` is state A if v is even and C if v is odd.

| frame | next frame |
|---|---|
| `A l::L, 0::w::R` | `land l`: `L`, `(l+2+w)::R` |
| `A L, 1::R` | **halt** |
| `A l::L, r::s::R`, r >= 2, s >= 1 | `A 1::(l+r-1)::L, s::R` |
| `A l::L, r::0::t::R`, r >= 2 | `C (l+r-1)::L, (t+3)::R` |
| `C 0::L, R` | `E L, 0::R` |
| `C l::L, R`, l >= 1 | `land (l-1)`: `L`, `(l-1)::0::R` |
| `E l::L, R` | `F (l+1)::L, R` |
| `F L, 0::R` | `F 0::L, R` |
| `F L, 1::s::R` | `C L, (s+1)::R` |
| `F L, 2::R` | **halt** |
| `F L, 3::R` | `A 1::0::L, R` |
| `F L, r::R`, r >= 4 | `A 0::L, (r-2)::R` |

`next_sound` proves each case for all lists, and `halts_iff` says that the machine halts from blank tape if and only if
the orbit of `A [], []` ends. With two jumps (all sweeps over an odd block, the whole transfer at the left end;
`lean/FastMap.lean`) the kernel follows 2^124 steps and compiled code 10^8000 steps without a halt (`runs_kernel`,
`runs_native`). `py/blocks.py check` compares every move with a plain simulator on random frames: 94,912 moves on 6,000
frames agree, 1,667 halts included.

**No halt in 10^10,000,000 steps, proved** (27 December 2026, `lean/Walk.lean`, `lean/WalkRun.lean`). The moves of the block map only look at the last two digits of a
block and at whether it is small. So all blocks can be kept as m·n + b with one common number n, whose binary digits are read from the end two at a time (`tr_ok`, `rule`);
when every m is a multiple of the smallest one, that block becomes the new n. This makes the run a walk on one number with the block lists in its state, and
`tools/lean/TM/FallWalk.lean` does many moves at once: the last half of the digits decides the first half of the moves, and so on down. The first 40,000 moves are made
one by one, the rest in jumps, until a block is longer than 10^10,000,000 (`native_decide`, 16 minutes, `lean/check_walk.sh`).

## A halt needs a round with a small first block (Lean, `lean/SmallStart.lean`)

A round starts at the left end of the tape in front of an odd block. Call a list *regular* if its blocks are not empty,
and all its gaps are `00` except that it may end in a single 0 and a block of six 1s.

**Theorem (`small_before`).** From a round start with a regular list and a first block of at least 7, the machine cannot
halt before it has passed a round start with a first block of 1, 3 or 5. (Each later round start is regular again.)

So a run that halts passes such a small round start after every regular one (`halts_small`). The 18th round of the real
run starts with the blocks 97, 140, 9, so a halt needs a small first block after it (`halts_small_blank`). In a run of
the map with the two jumps (`py/blocks.py run`, 499,245 rounds, a tape of about 10^26371 cells, not a Lean result) the
last round with such a first block is round 5; a round start has at most 9 blocks, and the tape has the single gap at
round 2 only.

Why this does not finish the proof: a large first block can shrink again. Random lists with first block 16 to 64 halt in
39 of 300,000 cases (blocks up to 1,000), with first block 64 or more in 0 of 600,000, but some lists with short later
blocks do come down round by round, for example `[43, 2, 3, 8, 23] -> [17, 26, 17, 23] -> [15, 11, 53, 12] -> [3, 5, 17, 59, 9] -> halt`. A
table of the first two blocks that can lead to a halt when the rest is free keeps growing, also when one of the other
blocks has to be longer than 10^6. More than 20 searches for a closed set of lists (n-grams of blocks with exact lengths
up to 64 and residues above) found none.

**No remainder rule and no growing quantity will do.** Suppose a rule only looks at the number of blocks, their remainders
mod 12, 24 or 48 and whether the first block is at least 7. It cannot separate the real run from a halt: halting lists fall in
the same class as later real rounds. Mod 24, `[29, 5, 26, 5, 9]` halts in its third round and is in the class of real round
32,925; mod 48, `[21, 19, 20, 371, 9]` halts in its third round and is in the class of round 32,281. The size of the tape does
not help either: `[15, 11, b, 12]` halts for 149,998 of the b up to 200,000, the largest included. And the first block
itself is not monotone (135 -> 33 and 231 -> 57 in the real run). A proof has to use the block lengths more finely
than that. (Found by random search over the classes of the first 500,167 rounds.)

## Does it halt?

The only undefined transition is D0, and D is entered only by B reading a 1. Two local patterns lead there, both
proved in Lean:

- `A> 0 1 0`: state A arrives on a 0 followed by an isolated 1 (`halt_a`, two steps). A round start with n = 1,
  `A> 000 1 00`, halts this way after 8 steps (`halt_start`).
- `F> 1 1 0`: state F, which runs right over a gap after E, finds a block of exactly two 1s (`halt_f`), e.g. a sweep
  with y = 2.

So the machine halts when a hole or a sweep meets a block of length 1 or 2 with the wrong parity. Blocks that small
do appear at the right end (every new block starts as `111` and grows by threes), so the question is whether one of
them is ever met at exactly the wrong size. Started from `A> 000 1^n 00 1^m` with small n, m the machine does halt
for some values (n = 1, n = 2, (n, m) = (17, 5), (18, 2), …), so a proof of non-halting has to use what the real run
keeps. The total number of 1s grows in every round seen. In random runs the chance to come down from size N to a small
first block falls roughly like N^-2.4, so at the size already reached a halt is extremely unlikely. That is an
estimate, not a proof.

## For later

- Exclude small first blocks: show that a round start of the real run never comes down to a first block 1, 3 or 5. This
  is a question about a Collatz-like map on short lists (at most 9 blocks seen), and needs either a quantity that keeps
  the first block large or a finite description of the lists that come down.

## Files

- `lean/Rules.lean`: `left`, `sweep`, `end3`, `walk`, `e_g2`, `e_one`, `e_three`, `g2_odd`, `halt_start`, `halt_a`,
  `halt_f`, for all values of their counts and any tape outside the pattern, generated by `py/gen_rules.py`
  (`bbtools.symtm`).
- `lean/BlockMap.lean`, `lean/FastMap.lean`, `lean/FastRun.lean`, `lean/SmallStart.lean`: the block map, its jumps, the
  compiled run and the theorem on small first blocks (hand-written).
- `lean/Walk.lean`, `lean/WalkRun.lean`: the block map as a walk on one number, and the long compiled run (hand-written).
- `py/blocks.py`: the block map in Python; `check` compares it with a plain simulator, `run` follows the real run.
- `py/accel.py`: exact accelerated simulator on a run-length tape (hole walks, A/C runs and F runs in one move, and
  jumps over repeated sweeps and transfers). `--rounds` prints the round starts.
- `c/rounds.c`: plain simulator printing the round starts, to check `py/accel.py` (identical for 6·10^10 steps; with
  the jumps switched off, `BLKP=0`, `py/accel.py` gives the same round starts as with jumps for 4.7·10^12 steps).
- `c/holes.c`: prints the run-length tape at each reversal of the head next to a `00` hole.

## Status

Open. Lean: the block map and `HaltsFromBlank` if and only if its orbit ends (kernel), a halt needs a later round start
with a first block 1, 3 or 5 (kernel), no halt in 2^124 steps by the kernel and in 10^10,000,000 by `native_decide`, and the
rules of `lean/Rules.lean` (kernel). Python: no halt until the tape has about 10^26371 cells (`py/blocks.py run 40`, the
jumps are the ones proved in Lean, the program is not).

## Pages

- [`pages/holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/explainer.html`](../../pages/holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/explainer.html)
- [`pages/holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/proof-status.html`](../../pages/holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/lean/check.sh
holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/lean/check_walk.sh      # 10^10,000,000 steps, 16 minutes
PYTHONPATH=tools/py python3 holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/gen_rules.py
python3 holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/accel.py 1e2000 --rounds | tail -3
python3 holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/blocks.py check
python3 holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/blocks.py run 40
gcc -O2 -o rounds holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/c/rounds.c && ./rounds 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB 3000000000
```

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^111 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
438 rules, each taking a whole family of tapes (words and runs with open counts) to another.
The kernel checks every rule against the machine and then runs the table for 40,960 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.

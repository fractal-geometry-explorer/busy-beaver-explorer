# 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---

bbchallenge id 39511. One of the six-state holdouts of bbchallenge, settled here on 25 December 2026: it halts from blank tape.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LF |
| B | 1RC | 1LD |
| C | 1LB | 1LE |
| D | 1LE | 0LD |
| E | 0LA | 0RE |
| F | 1RD | --- |

**A second proof, in Coq, by someone else (28 December 2026).** [busycoq pull request 172](https://github.com/ccz181078/busycoq/pull/172), by Alex Gu, open, proves that this machine halts, starting from the word-run rules in
google-deepmind/cryptids. `verify/WordRunW15.v` (commit `d145bce`) compiles here with Coq 8.20.1 in under 2 minutes, and its table is ours. It rests only on Coq's machine integers, so it does not
need the trust in Lean's compiler that our own Lean proof does. `coqchk` was stopped after 200 seconds without a verdict. This repository's own Coq proof is busycoq pull request 171 (open).

## What it does

Family: **Collatz-like (x6, x4/3) + frozen stack.**

Write `d` for `10010` and `c` for `1000`. Each time the tape grows on the right (17 times in 2.5·10^9 steps: the
logarithmic side) it reads

    0 d^h1 c d^h2 c ... c d^hk c (tail) E> 0

a stack of blocks of `d`s separated by single `c`s, followed by a short tail such as `d^6 1^2 0 d^7 1^2 0 d 1^2 0 d c`
(the tail alternates between ending in `d c` and in `d c^2`). Between consecutive events (computed, from the C run):

* a new block is pushed at the left end of the stack, and the block that was on top gains one `d`; all the blocks
  below stay as they are (`d^4 c d^12 c d^26 c d^49 c d^96 c d^566 c d^760` is frozen in place below the top);
* the new top is much larger than the old one: in the last rounds about 6 times and 4/3 times the old top,
  alternately (`95 -> 565 -> 759 -> 4545 -> 6067`), together with the parity of the tail;
* between events the head sweeps over the whole tape, so the left end grows like the square root of the steps.

| step | stack `h1 ... hk` (left to right) | tail |
|---|---|---|
| 656,289 | 95, 49, 26, 12, 4 | `d^2 1^2 0 d^7 1^2 0 d 1^2 0 d c` |
| 9,636,395 | 565, 96, 49, 26, 12, 4 | `d^8 1^2 0 d^3 1^2 0 d c^2` |
| 38,626,019 | 759, 566, 96, 49, 26, 12, 4 | `d^4 1^2 0 d^7 1^2 0 d 1^2 0 d c` |
| 613,097,321 | 4545, 760, 566, 96, 49, 26, 12, 4 | `d^10 1^2 0 d^3 1^2 0 d c^2` |
| 2,454,976,241 | 6067, 4546, 760, 566, 96, 49, 26, 12, 4 | `d^6 1^2 0 d^7 1^2 0 d 1^2 0 d c` |

**Halting.** The machine stops on F reading 1. F is entered only from A on a 1 (`1LF`, moving left), so a halt needs
`1 A> 1`: the head in A on a 1 with a 1 on its left.

The exact rule for the new top and the tail is the epoch map below.

## The epoch map (25 December 2026)

This is the table of `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` started in its state E. The map
from one epoch to the next is now known for that table (observed, exact on every tape tried): the tail is a counter with
Fibonacci levels, fed by the oldest stack entries. See "The epoch map" in
[that folder's README](../1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md) and `py/stackmap.py` there.
The machine halts if an oversized stack entry (7 times the sum of all earlier ones) is read while the counter is low.
This run then **halts when it reads block number 1.42·10^3890**, after about 10^(1.3·10^3890) steps. The halt is now proved
(below); the block number is from a program. See "Oversized entries" in that folder's README and `py/oversized.py`.

## The ordinary rounds are proved (25 December 2026)

The five ordinary kinds of round are proved in Lean for every level, counter and list of blocks: see "The ordinary rounds
are proved" in [`lean/` of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md), whose table is this one in a mirror. From blank tape this machine can halt only after a hard round, a
used-up counter in front of a first block that is too large (`main1`, with `native_decide` for the 9,636,175 steps to the
first round start). This run has no hard round in its first 20,000,000 rounds, by which time the last block has about
6.2 million digits (`py/roundmap.py far` there, Python).

The hard rounds and the halt are proved too, except for three exact sizes of the first block: see "The hard rounds and the
halt are proved" there. So a run of rounds from the start to a block that is too large proves a halt from
blank tape (`halt1` in `Reach.lean`).

## It halts (25 December 2026)

**Lean theorem `blank_halts1` in [`lean/arith/halt/Halt1.lean` of `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/arith/halt/Halt1.lean): this machine halts from blank
tape.** See "It halts" in [that folder's README](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md) for how it goes and what it rests on (`native_decide` for closed computations, about
3 minutes and 5 GB of memory). The block that stops it is a number with about 6.4·10^3889 digits.

## Status

**Halts from blank tape** (Lean theorem, see above). Also in Lean, by the kernel:

* `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps by the
  kernel, in 10,000,000 by `native_decide`.
* `lean/Rules.lean` (generated by `py/rules.py`): twenty-three shift rules over `(10010)^n`, `(1000)^n`, their
  rotations and `(011)^n`, `(101)^n`, `(110)^n` (for instance `cross_A_l_10010`: A runs left over `(10010)^n`
  leaving `(01000)^n`), for all `n` and any tapes around.

Computed: C run to 5·10^9 steps (no halt; the right-end events above are from it). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/explainer.html`](../../pages/holdouts/1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/explainer.html)
- [`pages/holdouts/1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/proof-status.html`](../../pages/holdouts/1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/lean/check.sh
holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/arith/check.sh     # the halt; fetches mathlib

```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`](../1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](../1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->

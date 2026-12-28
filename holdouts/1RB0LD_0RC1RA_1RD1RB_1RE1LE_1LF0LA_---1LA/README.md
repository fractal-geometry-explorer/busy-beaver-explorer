# 1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA

bbchallenge id 132972, group G08 (two-sided sqrt growth). Whether it halts from blank tape is **open**. Pages:
[`explainer.html`](../../pages/holdouts/1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/proof-status.html), both built from
[`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 0RC | 1RA |
| C | 1RD | 1RB |
| D | 1RE | 1LE |
| E | 1LF | 0LA |
| F | --- | 1LA |

## What it does

A bouncer over a tape of words. Both ends grow like the square root of the step count.

**Where it can halt.** Only in F reading a 0. F is entered only from `E>0` (1LF), so the machine halts exactly when
`0 E>0` occurs. In the first 10^8 steps F is entered 6,990,496 times, always onto a 1 (`c/haltwatch.c`).

**The tape** (`py/snapshots.py 1e7 L 100`):

    4319542 A>0 (01)^3 (1)^4 001010 (01)^3 (1)^6 001010 (01)^3 (1)^6 (00101)^3 (1)^4 (00101)^3 0 (1)^7 ...
    9863880 A>0 1 (10)^3 (1)^7 0 (1)^5 0 (01)^3 (1)^6 (00101)^3 (1)^4 001010 (01)^3 (1)^6 (00101)^3 (1)^4 ...

Left words: `001010 (01)^3 1^6`, `(00101)^k 1^4`, `0 1^7`, a few others. Right words: built from `101`, `01101`,
`10110`, e.g. `1010 111 010110 (101)^3 (01101)^3`. Periodic stretches appear and are rewritten.

## Status (27 December 2026)

Open. Lean, kernel: the halting configurations, that a halt needs A reading a 1 with `0 0 1` on its left, that the tape left of the head never holds `0 0` (so a halt only at the far left end), and that the learned sweep transducers are exact. Lean, compiled evaluation: **no halt in the first 10^9 steps** (blocks of 10 cells with a checked table). Trusted: no halt in 3.41·10^10 steps of the accelerated run. Measured: the left end settles into one list of 223 shapes of 24 cells, also for the two machines with the same table, and behind random right parts no settled left end halted in 1.8·10^8 extensions (see *The left end settles into one short list*). Missing: a proof that the left end stays in that list, which would decide the machine.

## What is proved (Lean)

The generated `lean/Blank.lean`: the halting configurations, no halt in 10^4 steps (kernel) and 10^7
(`native_decide`). Later results (the sweep transducers, no halt in 10^9 steps) are in the sections below and in the status page.

Kernel only, copied from [`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`](../1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/README.md)
(the same table with the states renamed, started in another state) with the names changed:

- `lean/Halt.lean` (`halt_needs_pattern`): a halt from blank tape passes through A reading a 1 with `0 0 1` on its
  left (A, D and E step left and F meets the second 0).
- `lean/LeftEnd.lean` (`reachable_nogap`, `halt_at_left_end`): left of the head the tape, from its leftmost 1, never
  holds two 0s in a row. The only transition that writes 0 and moves right is B0 → 0RC, and B is entered only by
  A0 → 1RB and C1 → 1RB, which write 1. So a halt needs A to read a 1 right next to the leftmost 1 of the tape.

## Computed / observed

- No halt in 10^9 steps (`tools/c/triage.c`).
- The halt-entry counts (`c/haltwatch.c`) and the word picture (`py/snapshots.py`).

## The left end settles into one short list (25 December 2026)

Observed, not proved: at every new leftmost cell the state and the first 24 cells form one of 223 shapes, the same 223 for all three machines with this table,
and random tapes fall into the same list within 30 left extensions. The tapes that do halt start differently. Programs, numbers and why this is not
yet a proof: [`attractor/`](attractor/README.md).

## Open, and next steps

- List the words and how each is changed by a left-moving and a right-moving pass; if the set is finite and closed,
  a closed-language (CTL-style) argument on words rather than single cells might work where window-CTL with K <= 7
  failed.
- The list of left-end shapes is thin because the tape is almost entirely two words, `01010` and `11111110` (at 4·10^9 steps less than 1% of the cells fit neither). A set that forgets whole words
  still reaches a halt or does not close; the next try is to split it by what the real runs tell apart ([`attractor/`](attractor/README.md)).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`](../1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D; it is this table started in state C
- [`1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE`](../1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE/README.md): rename A→D, B→E, C→F, D→A, E→B, F→C; it is this table started in state D

<!-- end of related machines -->

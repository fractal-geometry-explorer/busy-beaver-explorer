# 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE

bbchallenge id 111043. Halting from blank tape is open. The tape is hundreds of blocks of `10` with roughly halving large blocks at the left.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1RC | 0RF |
| C | 1RD | 1LE |
| D | 1RE | --- |
| E | 1LF | 1LE |
| F | 1RA | 0LE |

## What it does

With `a = 10` and `b = 110`, at the moments the head extends the tape, the tape is a list of blocks `a^x` separated
by `0`, `0^3`, `b` or `1^2 b`. At step 9,866,788,243:

    E> 0 a^6 b a^26719 b a^3 b a^6 b a^6670 0 a^10 0 a^6669 b a^4 b a^18 0 a^3334 0 a^7 b a^43 1^2 b a^1683 ...

453 blocks; the largest are 26719, 6670, 6669, 3334, 1683, 823, 630, 525 (roughly halving), and 377 are shorter
than 20. The width grows like 1.14·sqrt(t) (32,845 at step 8.0·10^8, 112,986 at 9.87·10^9).

## What is proved

- Lean, kernel (`lean/Rules.lean`, from `py/rules.py`): the sweep rules

    L (01)^n E> 0 R -> L E> 0 (01)^n R
    L (10)^n F> 1 R -> L F> 1 (10)^n R
    L (1010101)^n F> 1 R -> L F> 1 (1010110)^n R
    L A> (10101)^n R -> L (01010)^n A> R
    L (10101)^n F> 1 R -> L F> 1 (10110)^n R
    L A> (0101010)^n R -> L (1010101)^n A> R
    L (101)^n F> 1 R -> L F> 1 (110)^n R
    L A> (1)^n R -> L (0)^n A> R
    L A> (0101)^n R -> L (1010)^n A> R
    L A> 0 1 R -> L 1 0 F> R,   L F> 0 1 R -> L 1 0 A> R      (parity of a crossed block)
    L A> 0 0 0 1 R -> L 1 1 1 D> 1 R                          (the start of a halt)

- Lean (`lean/Blank.lean`, generated): the halting configurations, no halt in 10^4 / 10^7 steps.

Everything under "What it does" is observation from simulation, not proof.

## Decode (5 December 2026)

Shared write-up with 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF and 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC: [`../halving-cascade/README.md`](../halving-cascade/README.md).
The first five blocks of the cascade are an exact driver: at every sweep from step 2·10^7 to 10^10 their shape
repeats every 64 sweeps and they grow by exactly 64, 16, 16, 8 and 4 cells per 64 sweeps (a binary counter whose
digit j moves once every 2^j sweeps). The same driver, with the same 16-sweep pattern of where each sweep turns,
runs in all three machines; 3 of every 16 sweeps go past it into the irregular end, and that is where the machines
differ. Trusted computation (`holdouts/halving-cascade/py/cascade.py`), not proved.

Moving right, A and F cross copies of `01` and each copy swaps them (`parity_A_01`, `parity_F_01`): a rightward
sweep carries the parity of every block it crosses, which is why the sizes halve. A halt needs D on a 1, which needs
`A> 0 0 0 1` (`halt_A_wall3`): a rightward sweep entering a run of three or more 0s from its left end; in 10^10 steps
that never happens, while walls are hit from the right about 169,000 times. From step 3·10^9 on, seven blocks are
exact (period 1,024) with the same growth as in 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF, and the deep sweeps of
the two machines agree more often than with 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC.

## The first two blocks never stop, whatever stands beyond them (Lean, 24 December 2026)

Cut the tape a little way into the third block. On the left stand the first two blocks, `(1010)^(a+3)` and
`(1010)^(b+3)`, with the defects around them; on the right n pairs `10` and then **any** tape Y. `forever`
(`lean/Forever.lean`, checked by Lean's kernel, no assumption on Y): if n is at least 11, then either

- the left part is the same again every 16 sweeps for ever, the first block 16 cells and the second 4 cells longer each
  time, or
- at some arrival at the pairs the head never comes back over the last three of them: the machine halts further right, or
  stays there for ever.

The run from blank tape is at the start of this cycle after 175,739 steps (sweep 128, a = 48, b = 4, n = 13;
`run_from_blank`, `lean/FromBlank.lean`, also in the kernel). So if the machine halts, the head has first been lost beyond
the second block (`lost_of_haltsFromBlank`), and the driver of the decode above is a theorem as far as its first two blocks
go. How the proof works, and the numbers for all three machines, is in section 6 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

## Halt chain (24 December 2026)

A halt needs a run of three 0s made with the head on its left, and the only way found to make one is a chain of four
visits of the rightward sweep to one place, arriving in A, F, A, F: `0 0 1 0 0` becomes `1 1 1 0 0`, then
`0 1 1 0 0`, then `0 1 0 0 0`, then the machine halts. Each step is proved in Lean for every tape around it
(`chain1_make_111_00`, `chain2_F_turns_at_111`, `chain3_wall_left_of_head`, `chain4_halt`, `chain4_safe` in
`lean/Rules.lean`). In 4·10^10 steps the run got 4 times at visit 1, once at visit 2, never at visit 3. Not a proof either way; see section 5 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

## The same question as another holdout (Lean, 25 December 2026)

`RayPair.halts_iff` ([`../ray-pair/`](../ray-pair/README.md), kernel only): this machine halts from blank tape if and only if
[`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`](../1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/README.md) does. The tables are the same up to names, and after 1,005 and 3,095 steps the two tapes differ
only at the left end, in a way that never shows in how the head comes back.

In that machine's folder the run is decoded (a ray among walls) and run to 2.4·10^14 steps without a halt; both now apply here.

## One core in nine machines (25 December 2026)

Seven transitions of this table, with what the machine does on `0 1` and `0 0 1`, are the same in nine holdouts up to the
names of the states and left/right. Lean (kernel) proves that each follows that core from any tape and halts exactly when
a sweep runs into `0 0 0 1`, as long as it never runs into `0 0 0 0`, the only place where the nine differ. The core, the
list of the nine, and the rules for one doubled cell on alternating ground are in section 7 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

**A halt needs a chain of four visits** (Lean, kernel, `H111043_chain` in `../halving-cascade/lean/NineChain.lean`): from blank tape
the machine can halt only after it has come to `c> 0 1 0 0 R`, then `a> 1 1 1 0 0 R`, then `a> 1 0 0 R`, then `c> 0 0 R`,
with the same tape `R` behind, which contains a 1. This does not decide the machine.

## Open

Halting. No rule for the blocks is known; the halving sizes suggest a binary counter but this is not established.

## For later

- Track the large blocks only (sizes above 500) from extension to extension and look for a carry rule.

## Reproduce

```sh
python3 holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/py/cycle16.py    # rewrites lean/Cycle16.lean, Cycle16Glue.lean, FromBlank.lean
python3 holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/py/returns.py    # rewrites lean/ReturnData.lean
tools/c/tokrun 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE 10000000000 a=10,b=110 LR 100000
python3 holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/py/rules.py > holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/lean/Rules.lean
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/lean/check.sh
```

## The signal tidies itself (27 December 2026)

A wall learns only the word of phases in which the heads arrive, and hands on a word to its right. In the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, which has the same core, every 19 walls or so halve the number of
places where that word falls out of its rhythm of threes, and it consists more and more of stretches of `bbbaaabbbaaa…`. Lean proves (kernel only) that such a tidy signal moves a row of walls, however many, four cells to the left per period and changes nothing else, so the machine cannot halt while the signal is tidy (`H111043_tidy`, `holdouts/halving-cascade/lean/TidyNine.lean`). A second theorem (`holdouts/halving-cascade/lean/Charge.lean`, kernel only) sets a limit: the number of `b` less the number of `a`, modulo 3, passes every row of walls, so an irregular place that carries such a charge is never tidied away by walls. What stays open is whether the irregular places that get through can halt it. Details: `holdouts/halving-cascade/README.md`, sections 15 and 16.

## Pages

- [`pages/holdouts/halving-cascade/tidy-signal.html`](../../pages/holdouts/halving-cascade/tidy-signal.html)
- [`pages/holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/explainer.html`](../../pages/holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/explainer.html)
- [`pages/holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/proof-status.html`](../../pages/holdouts/1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other's, even up to a shift of the tape. But the tapes come to agree except at the left end, and it is proved that the two halt together or not at all (Lean: `RayPair.halts_iff`, `holdouts/ray-pair/lean/Pair.lean`). So these two are one halting question.

- [`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`](../1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D; it is this table started in state C

<!-- end of related machines -->

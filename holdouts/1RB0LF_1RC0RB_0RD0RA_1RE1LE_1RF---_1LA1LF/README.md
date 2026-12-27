# 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF

bbchallenge id 129932. A big block (10)^B grows at the left end and is copied down a cascade of blocks of sizes about B/4, B/4, B/8, B/16, B/32, ..., which ends in an irregular region on the right that grows slowly.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1RC | 0RB |
| C | 0RD | 0RA |
| D | 1RE | 1LE |
| E | 1RF | --- |
| F | 1LA | 1LF |

## What it does

The left side grows like √t: a block `(10)^B` at the left end gains a cell on most sweeps. Behind it the tape is a
**cascade** of blocks whose sizes halve. At step 972,317,882 (compressed, `(10)^5` is `10` five times):

    (10010)^2 (10)^8343 (01010)^2 (10)^4 (01)^2089 (10)^4 (01)^2086 (00101)^2 (01)^18 0^4 (10)^1063 1 (10)^4
    (01)^10 (10)^527 (01)^10 0 (01)^4 (10)^6 1 (10)^271 (01)^4 0 (01)^211 (10)^88 (01)^108 …

8343, 2089, 2086, 1063, 527, 271: about B, B/4, B/4, B/8, B/16, B/32. Near step 2·10⁹ it is 11,949 | 2,989
2,989 | 1,514 | 751 | 382, the same proportions, all growing with B. Below a few hundred the cascade turns into an
**irregular end** (blocks of 10 to 100, walls `0^3`, `0^4`, `1^3`, `1^4`), which is most of the right side; it
grows slowly (t^0.20).

In plain words: a binary counter whose high digits are long, clean blocks (each half the size of the one before)
and whose low digits are a churning mess at the far end.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift and parity rules of the rightward sweeps and the start of a halt (section Decode), and the shift rules of the leftward sweeps across `(10)^n` (state A) and `(01)^n` (state F) (`shift_l_A_10`, `shift_l_F_01`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## Decode (5 December 2026)

Shared write-up with 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC and 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE: [`../halving-cascade/README.md`](../halving-cascade/README.md).
The first five blocks of the cascade are an exact driver: at every sweep from step 2·10^7 to 10^10 their shape
repeats every 64 sweeps and they grow by exactly 64, 16, 16, 8 and 4 cells per 64 sweeps (a binary counter whose
digit j moves once every 2^j sweeps). The same driver, with the same 16-sweep pattern of where each sweep turns,
runs in all three machines; 3 of every 16 sweeps go past it into the irregular end, and that is where the machines
differ. Trusted computation (`holdouts/halving-cascade/py/cascade.py`), not proved.

Moving right, B and C cross copies of `10` and each copy swaps them (`parity_B_10`, `parity_C_10`; A and B cross
`01` the same way): a rightward sweep carries the parity of every block it crosses, which is why the sizes halve. A
halt needs `C> 0 0 1`, so a rightward sweep entering a run of three or more 0s from its left end (`halt_B_wall3`:
`B> 1 0 0 0 1`, `halt_A_wall4`: `A> 0 0 0 0 1`); in 10^10 steps that never happens, while such walls are hit from the
right about 155,000 times.

## The first two blocks never stop, whatever stands beyond them (Lean, 24 December 2026)

Cut the tape a little way into the third block. On the left stand the first two blocks, `(1010)^(a+3)` and
`(1010)^(b+3)`, with the defects around them; on the right n pairs `10` and then **any** tape Y. `forever`
(`lean/Forever.lean`, checked by Lean's kernel, no assumption on Y): if n is at least 11, then either

- the left part is the same again every 16 sweeps for ever, the first block 16 cells and the second 4 cells longer each
  time, or
- at some arrival at the pairs the head never comes back over the last three of them: the machine halts further right, or
  stays there for ever.

The run from blank tape is at the start of this cycle after 94,777 steps (sweep 128, a = 29, b = 5, n = 14;
`run_from_blank`, `lean/FromBlank.lean`, also in the kernel). So if the machine halts, the head has first been lost beyond
the second block (`lost_of_haltsFromBlank`), and the driver of the decode above is a theorem as far as its first two blocks
go. How the proof works, and the numbers for all three machines, is in section 6 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

## Halt chain (24 December 2026)

A halt needs a run of three 0s made with the head on its left, and the only way found to make one is a chain of four
visits of the rightward sweep to one place, arriving in B, A, B, A: `0 0 1 0 0` becomes `1 1 1 0 0`, then
`0 1 1 0 0`, then `0 1 0 0 0`, then the machine halts. Each step is proved in Lean for every tape around it
(`chain1_make_111_00`, `chain2_A_turns_at_111`, `chain3_wall_left_of_head`, `chain4_halt`, `chain4_safe` in
`lean/Rules.lean`). In 10^13 steps the run got 46 times to visit 1, 18 times to visit 2 and never to visit 3. Not a
proof either way; see section 5 of [`../halving-cascade/README.md`](../halving-cascade/README.md).

## One core in nine machines (25 December 2026)

Seven transitions of this table, with what the machine does on `0 1` and `0 0 1`, are the same in nine holdouts up to the
names of the states and left/right. Lean (kernel) proves that each follows that core from any tape and halts exactly when
a sweep runs into `0 0 0 1`, as long as it never runs into `0 0 0 0`, the only place where the nine differ. The core, the
list of the nine, and the rules for one doubled cell on alternating ground are in section 7 of
[`../halving-cascade/README.md`](../halving-cascade/README.md).

**A halt needs a chain of four visits** (Lean, kernel, `H129932_chain` in `../halving-cascade/lean/NineChain.lean`): from blank tape
the machine can halt only after it has come to `c> 0 1 0 0 R`, then `a> 1 1 1 0 0 R`, then `a> 1 0 0 R`, then `c> 0 0 R`,
with the same tape `R` behind, which contains a 1. This does not decide the machine.

## Open

Whether it halts. The cascade is measured; the irregular end, where a halt would have to happen, is not
understood. Same family as 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC in this batch (the same cascade B, B/4, B/4,
B/8, …); the batch notes pair it with 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF (another batch), which differs in
two transitions.

## For later

More than a day. Next: (1) find the macro step that adds one cell to B and the cascade's response (does each
block grow when the next larger one passes a multiple of 2?); (2) test whether the irregular end is a fixed finite
transducer acting on a sequence of counts; (3) compare with 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC.

## Reproduce

```sh
python3 holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/py/cycle16.py    # rewrites lean/Cycle16.lean, Cycle16Glue.lean, FromBlank.lean
python3 holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/py/returns.py    # rewrites lean/ReturnData.lean
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/lean/check.sh
python3 holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
```

## The signal tidies itself (27 December 2026)

A wall learns only the word of phases in which the heads arrive, and hands on a word to its right. In the run of `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`, which has the same core, every 19 walls or so halve the number of
places where that word falls out of its rhythm of threes, and it consists more and more of stretches of `bbbaaabbbaaa…`. Lean proves (kernel only) that such a tidy signal moves a row of walls, however many, four cells to the left per period and changes nothing else, so the machine cannot halt while the signal is tidy (`H129932_tidy`, `holdouts/halving-cascade/lean/TidyNine.lean`). A second theorem (`holdouts/halving-cascade/lean/Charge.lean`, kernel only) sets a limit: the number of `b` less the number of `a`, modulo 3, passes every row of walls, so an irregular place that carries such a charge is never tidied away by walls. What stays open is whether the irregular places that get through can halt it. Details: `holdouts/halving-cascade/README.md`, sections 15 and 16.

## Pages

- [`pages/holdouts/halving-cascade/tidy-signal.html`](../../pages/holdouts/halving-cascade/tidy-signal.html)
- [`pages/holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/explainer.html`](../../pages/holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/explainer.html)
- [`pages/holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/proof-status.html`](../../pages/holdouts/1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](../1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A and exchange left and right; it is this table started in state F, in a mirror

<!-- end of related machines -->

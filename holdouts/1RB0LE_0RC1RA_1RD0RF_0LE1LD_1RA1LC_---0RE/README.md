# 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE

bbchallenge id 160345. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Analysed by hand from the generated folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 0RC | 1RA |
| C | 1RD | 0RF |
| D | 0LE | 1LD |
| E | 1RA | 1LC |
| F | --- | 0RE |

## What it does

**Left part.** A long run of the period-3 word `100` (written `011`, `101` after leftward sweeps). The sweeps over
it, both directions, are proved shift rules (`lean/Rules.lean`).

**Right part: levels of blocks.** Blocks `1^(6k+1)` separated by `00`, sorted by length. The right end at step
372,052,921:

```
(100)^1560 (111001111)^503 1^7 00 1^13 00 1^13 00 ... 1^13 00 1^7 00100 1^17 00 1^19 00 1^19 00 ...
```

At step 370,082,314 (width 18,974): `(100)^1520`, then 502 blocks of 7, 306 of 13, 97 of 19, 59 of 25, 19 of 31,
11 of 37, 4 of 43, 2 of 49, the levels separated by single blocks of other lengths (11, 17, 23, ...). The counts fall
roughly geometrically: a counter-like hierarchy.

## Halting

F0 is the only halting transition, reached as `C>1 0`. It cannot happen inside the `100` part; whether the right
part ever produces it is open.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (from `py/rules.py`, kernel): the four sweep rules over the left part (`e_left`, `d_left`, `a_right`, `b_right`).
- Computed (`tools/c/triage.c`): no halt in 10^9 steps.

Everything else on this page is heuristic: read off runs of up to 2·10^9 steps (`tools/c/tokrun.c`), not proved.

## For later

- Write the sweep over one block `1^(6k+1) 00` as a rule (both directions), then find what turns a block of level k
  into level k+1: that would give the counter explicitly and its carry rule.

## Reproduce

```sh
python3 holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/py/rules.py | diff - holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/lean/Rules.lean   # the rules file is current
gcc -O2 -o tokrun tools/c/tokrun.c
./tokrun 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE 400000000 x=0 LR 2000 | tail -4   # the tape each time the head extends it (x is a 0)
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 3.82x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.00x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 1,761 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE 400
```

## Halts-iff through the macro engine of the same table (23 December 2026)

This machine is the table of [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md) with the states renamed, started
in that table's state B. That folder's `lean/Engine.lean` has a macro engine proved for every tape and every state,
and its `lean/Siblings.lean` proves `H160345Sib.halts_iff`: this machine halts from blank tape if and only if the engine,
started on the empty tape in state B, stops. Kernel only, no hypothesis. `lean --run EngineRun.lean 300000 B` in
that folder makes 300,000 engine moves without stopping, to a tape of about 5.9·10^32 cells (2^108). The machine is still open.

## Past 10^185 steps with the proved engine (25 December 2026)

The engine of the section above, compiled to a native program (`lean/bigrun.sh`, `lean/BigRun.lean` in that folder), makes
6,000,000 moves from the empty tape in state B without stopping. Its tape is then 2^616 cells long, more than 10^185, so
**this machine does not halt in its first 10^185 steps** (a tape of N cells takes at least N steps). That the engine follows the
machine is a kernel theorem (`halts_iff_node`); that this run did not stop is a computation, and since 27 December
also a theorem by compiled evaluation (next section). An
older run of busycoq PR 93's engine, moved to this table, got to a tape of about 10^553 cells (`holdouts/REDUCED_EQUIVALENCE_SCREEN.md`);
that engine is not proved for this table.

## In step with a machine of another table (27 December 2026)

This machine and [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`](../1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/README.md) have different tables, and their runs from blank tape stay in step: again and again the two
tapes are the same except for one extra cell next to one of the heads. Lean proves (`PairJ.in_step`, [`StepPairs.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/StepPairs.lean)) that
11 such positions follow one another for ever, whatever stands farther out on the tape, unless the cells next to the
heads show one of three events: the first makes one machine halt, the second the other, and after the third they can
part. So neither machine can halt before one of the three comes up. The events can be read off
one table: neither machine halts if every 0 that state C of [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md)'s table reads is the start of `000` or `0110`
(`neither_halts`). **In the real runs an event does come up**, the third one, at a tape of about 2<sup>1400</sup> cells
(after 74,886,931 rules of that table's faster engine; an earlier run of 11,000,000 moves of the first engine had stopped short of it). Up to there the two machines
share one run; from there they can part, so their questions stay two questions.

**A proved bound.** [`CalmMachine.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmMachine.lean) has a stricter copy of that table, which halts as soon as an event comes up. Every
rule of the macro engine holds for the copy too, with the same proofs, and `CalmPair.lean` proves that both machines of the
pair run on for as long as the copy does (the one of table W for a third as many steps). Lean's kernel runs the engine for
20,000 moves: this machine does not halt in its first 2<sup>27</sup> steps (`CalmRun.first_lasts`, no compiled code).

**How long both run (Lean).** [`Fast.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Fast.lean) is a faster macro engine for that table, proved for every tape: a rule costs the same for every
block length, and calls to the far end skip the blocks between. Run on a copy of the table that halts at an event
([`CalmMachine.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmMachine.lean), [`CalmPair.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmPair.lean)), it gets to the event itself, and with that this machine **does not halt in its first 10<sup>421</sup> steps**
(`CalmLong.firstJ`, `native_decide`). The engine for the table itself goes on: 500,000,000 rules, a tape of 2<sup>3760</sup> cells, so **no halt in
the first 10<sup>1131</sup> steps** (`FastLong.longJ`, `native_decide`).

The same holds for two more pairs of machines with these two tables; see
[EQUIVALENCES.md](../EQUIVALENCES.md#two-tables-in-step-three-pairs-of-open-machines-27-december-2026).

## Pages

- [`pages/holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/explainer.html`](../../pages/holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/explainer.html)
- [`pages/holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/proof-status.html`](../../pages/holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/proof-status.html)

## Check

```sh
holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/check.sh && holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/bigrun.sh /tmp/bigrun && /tmp/bigrun 6000000 100000 B   # minutes
holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/check_long.sh     # the long runs of the six machines, half an hour
. /etc/profile.d/lean.sh && holdouts/1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/lean/check.sh
```

## Halts-iff through the macro engine of the same table (26 December 2026)

This machine is the table of [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md) with the states renamed, started
in that table's state B. That folder's `lean/Engine.lean` has a macro engine proved for every tape and every state,
and its `lean/Siblings.lean` proves `H160345Sib.halts_iff`: this machine halts from blank tape if and only if the engine,
started on the empty tape in state B, stops. Kernel only, no hypothesis (axioms propext and Quot.sound; rechecked on
26 December 2026).

**No halt in the first 10^185 steps.** The engine compiled to a native program (`lean/bigrun.sh` in that folder) makes
6,000,000 moves from the empty tape in state B without stopping (8 minutes). Its tape is then 2^616 cells long, more than
10^185, and a tape of N cells takes at least N steps. That the engine follows the machine is a kernel theorem; that this
run did not stop is a computation. The machine is still open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`](../1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C
- [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

<!-- end of related machines -->

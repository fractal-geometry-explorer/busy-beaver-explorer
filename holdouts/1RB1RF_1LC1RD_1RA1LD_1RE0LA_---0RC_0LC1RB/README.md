# 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 110862. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 1RD |
| C | 1RA | 1LD |
| D | 1RE | 0LA |
| E | --- | 0RC |
| F | 0LC | 1RB |


## Decided upstream (10 December 2026): never halts

[busycoq pull request 149](https://github.com/ccz181078/busycoq/pull/149) (Alex Havrilla; upstream on 12 December 2026 as BB6 2c891f3 `verify/Sk1Class1_M5_Binary.v`, theorem `TM101.nonhalt`; not rebuilt here: native_check_eq) proves `nonhalt : ~ halts tm c0` (11,906 lines).
Compiled here on 10 December 2026 (Coq 8.20.1, BB6 e4a955c, 180 s, closed under the global context). It uses the engine of pull request 146 (base-4 countdown odometer, symbolic block lengths as base-3 towers with residues modulo powers of 2, 3 and 5): a checked entry run of 263,397 accelerated steps reaches a five-counter configuration satisfying an invariant `InvM5`, and fifteen checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts. Pull request 148 proves its twin 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD the same way.

## Independent cross-check in Coq (10 December 2026)

Before we knew of pull request 149, this repository made the same proof independently: a 105-line file on top of the twin port, by the same route as the B start of #146's own table. 57 s after the twin. It is closed under the
global context on busycoq BB6 e4a955c (Coq 8.20.1). Files and `build.sh` are in `coq/`. Pull request 149 is
the deciding proof, and ours is a cross-check of it. How and why it works:
[`../recent-proofs/upstream-prs-143-146-dec10.md`](../recent-proofs/upstream-prs-143-146-dec10.md).

## What it does: two periodic regions that turn into each other

The tape is made of two periodic regions, the 6-cell words `111010` and `111110` (each seen at any phase), and only
one to three defects (blocks of 2, 4, 6, 7 or 8 ones). Counting the blocks (`tools/c/tmrun ... every`,
`py/regions.py`), the number of `111010` words and of `111110` words swing back and forth while the tape grows:

| steps | tape length | words `111010` | words `111110` |
|---|---|---|---|
| 10^9 | 57,981 | 4,413 | 5,245 |
| 2·10^9 | 78,391 | 10,705 | 2,356 |
| 2.9·10^9 | 89,373 | 14,630 | 260 |
| 3·10^9 | 90,429 | 7,094 | 7,972 |
| 4·10^9 | 99,895 | 7,333 | 9,314 |

Sweeping right, in every state, the head turns each `111010` into a `111110` (at the matching phase), 6 steps a word:
`sweepA` ... `sweepF` in `lean/Rules.lean`, proved for any number of words. How words turn back the other way has not
been worked out. The tape length grows like the square root of the step count (length^2 / steps stays near 2.5); most of the
tape is left of the start, the right end barely moves.

This is the same picture as its relative `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` (two regions converting into
each other), with even fewer defects.

## The twin, and why no closed defect set exists (5 December 2026)

**This machine is the twin of [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](../1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md)**:
the two write the same tape, step for step, as far as anyone has run them (observed; the twin's `lean/Twin.lean`
proves it up to the first break, state D here being D there). That folder decodes the run: the two regions are
the pairs `ba = 111010` (blocks) and the separators between them are the base-4 digits `a, b, ab, bb`; the head
goes from the left end to the first digit and back once per increment (four digit rules in Lean, for all block
lengths), and **every block is a countdown timer** that loses two pairs per cycle of the digit after it. The words
`111110` seen here are the same pairs in the middle of the leftward sweep. The same table started in another state
is [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md), whose
countdown (with its own twin) is the best-studied of the family.

So the "few defects" of the first look are the counter's digits, and what decides halting is how the timers run
out, not where the defects sit. The screen of 5 December (lead 36: search a closed set of defect configurations)
settles that question in the negative:

- **Tapes of exactly the counter shape, with short blocks, halt** (`lean/Perturbed.lean`, proved by evaluation):
  from `D> 0 b (ba)^3 a (ba)^3 a 1^4` this machine halts at step 78,382, and from `D> 0 b (ba)^7 a (ba)^4 a 1^4` at
  step 210,159 (E reads 0). These are the twin's two halting tapes (its `lean/Perturbed.lean`), which halt here too.
- Of 300 random counter tapes (1 to 3 inner digits, blocks 1 to 6), 22 halt within 10^7 steps here and 16 for
  the twin; all 16 of the twin's halt here as well (`py/shape_screen.py`, trusted).

So no invariant that looks only at the shape of the tape (which digits and defects sit where, with the block
lengths forgotten) can prove that this machine never halts. A proof has to follow the block lengths, exactly as
for its twin and for the countdown pair above (lead 19 of the 5 December list).

## The twin's chunk model holds here too (9 December 2026)

This machine has the same sweep starts as its twin at the same step counts (state D at the left end, reading 0; all
144,432 of them up to 3·10^10 steps, compared by the twin's `py/simc.c`). The twin's model of the run on chunk lists
(eleven sweep rules and four tape identities, see [its README](../1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md)) is therefore this run's model too,
and Lean proves it for this machine's own table: `lean/ModelRules.lean` (generated by the twin's `py/xlean.py` with
`XM=1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB XNS=H110862 XQ=E`) has every rule for all block lengths and carry lists, and `lean/Model.lean` gives
`halts_imp_stuck`: a halt from blank tape needs the model to reach a chunk list no rule covers (kernel only). The
model is the same Lean function in both folders; this ties each machine to the model, not the two machines to each
other (a break of the twin tie is not a stuck model).

## Does it halt?

The only halt is E reading 0, entered only from D reading 0 (D0 = 1RE): the machine stops exactly when the head in
state D reads `0 0` (`halt00`, `halt00_stop`). The proved sweeps end without halting, so a
halt would have to come from a defect or a turn at an end. The C simulator runs **10^11 steps** without a halt.

`bbtools.cycles` finds no repeated cycle at the tape ends, because the sweeps rewrite the whole tape, so no
accelerated run is available; whether the swinging of the two regions is regular is not known.

## For later

Stopped at: the two regions, the sweep rules and the halting condition in Lean, the plain run to 10^11 steps, and
(5 December) the twin's counter reading with two halting counter tapes in Lean. Next: the twin's open questions are
this machine's: when the timers run out (the region-memo runs of both machines are past 10^27,000 steps), and a
Lean proof of the twin correspondence for all steps, which would make the two one question.

## Files

- `lean/Rules.lean` (generated by `py/rules.py`): `sweepA` ... `sweepF`, `halt00`, `halt00_stop`.
- `py/regions.py`: counts the blocks of each length in tapes printed by `tools/c/tmrun MACHINE STEPS every N`.
- `lean/Perturbed.lean`: two counter tapes with short blocks from which the machine halts (`native_decide`).
- `py/shape_screen.py`: random counter tapes, run here and on the twin (`tools/c/batchrun.c`).

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Rules.lean`, kernel): the sweeps and the halting condition.
C (`tools/c/tmrun.c`): no halt in 100,000,000,000 steps. Lean (`lean/Perturbed.lean`, `native_decide`): two tapes
of the counter shape with short blocks halt, so no shape-only invariant decides the machine.

## The twin tie contains both halting questions (9 December 2026)

The step-for-step tie between 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD and 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB (`Twin.lean`) holds under the condition NoBreak. `lean/Detector.lean` in [the other folder](../1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md) pins the
condition down (Lean kernel):

- `noBreak_iff`: NoBreak holds exactly when neither machine halts **and** the locked runs never meet the one break
  that is not a halt (B entered from A reading 0 now reads 1: 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD writes 0 and goes to C, 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB writes 1 and goes to D).
  So proving NoBreak means proving both machines never halt, and more.
- `noBreak_iff_det`: NoBreak holds exactly when the 7-state machine `1RB1RE_1LC---_1RA1LD_1RG0LA_0LC1RF_---1RD_---0RC` never halts (state B split: B is B entered
  from A, G is B entered from D). It halts at the first break.

Accelerated run of that detector: no halt in 10^7585 steps (`python3 tools/py/bbtools/regaccel.py 1RG1RE_1LC0RC_1RA1LD_1RH0LA_0LC1RF_---1RD_1LC---_---0RC 6 1500`,
the same detector with renamed states; trusted), so the two machines run step for step, and neither halts, at least
that long.

Tried and not found: a local refutation of any break (backward reasoning does not close within depth 40), and a local
link after a break (from 3,000 random finite tapes, the survivor of a halt runs on for 10^6 steps in about a third of
cases).

## Pages


- [`pages/holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/explainer.html`](../../pages/holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/explainer.html)
- [`pages/holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/proof-status.html`](../../pages/holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB 100000000000
./tmrun 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB 4000000000 every 100000000 > every.txt && python3 holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/py/regions.py every.txt
gcc -O2 -o /tmp/batchrun tools/c/batchrun.c && python3 holdouts/1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/py/shape_screen.py 300 1e7
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same run as [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](../1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md) (observed, not proved).** At every one of the first 10^7 steps from blank tape the two machines have the same tape and the head on the same cell. Their tables differ, and no renaming of the states turns one into the other. While they run, the states pair up as A–A, B–B, B–F, C–C, D–D, E–B, F–E (this machine first), which is not one to one. Transitions not used in these steps: this machine never uses E0 and the other never uses F0. Lean proves (`lean/Twin.lean` in the other machine's folder, `lock_or_break`, `not_halts_of_noBreak`) that the two runs have the same tape, the same head position and paired states up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C

<!-- end of related machines -->

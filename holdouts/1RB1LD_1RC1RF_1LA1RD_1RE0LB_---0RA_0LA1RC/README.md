# 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 157488. One of the six-state holdouts whose halting from blank tape is open. In every run so far (10^9 steps) it writes the same tape as
[`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md), step for step. Lean proves this up to this machine's halt, if it ever halts (`lean/TwinTape.lean`, below).
What is proved or computed there about the tape holds here. The tools are in that folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 1RF |
| C | 1LA | 1RD |
| D | 1RE | 0LB |
| E | --- | 0RA |
| F | 0LA | 1RC |


## Decided upstream (10 December 2026): never halts

[busycoq pull request 147](https://github.com/ccz181078/busycoq/pull/147) (Alex Havrilla; upstream on 12 December 2026 as BB6 2c891f3 `verify/Sk1Class1_M5_Binary.v`, theorem `TM100.nonhalt`; not rebuilt here: native_check_eq) proves `nonhalt : ~ halts tm c0` (11,896 lines).
Compiled here on 10 December 2026 (Coq 8.20.1, BB6 e4a955c, 165 s, closed under the global context). It is the proof of pull request 146 (for this machine's twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD) adapted to this table: the tape is a list of tokens with an odometer (the base-4 countdown), the odometer cycle, a 6-cycle drain and a third-stage rule are proved against the machine, and block lengths are tracked symbolically as base-3 power towers with residues modulo powers of 2, 3 and 5. A checked entry run of 207,463 accelerated steps reaches a configuration with five counters satisfying an invariant `InvM5`, and fifteen checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts.

## Independent cross-check in Coq (10 December 2026)

Before we knew of pull request 147, this repository made the same proof independently: busycoq pull request 146's proof for the twin with `coq/twin146.patch` applied (133 lines, made by `coq/port.py`): the twin's table, step lemmas and stepping tactic, and the right-facing configuration split into states E and C. 145 s; coqchk OK (21 min). It is closed under the
global context on busycoq BB6 e4a955c (Coq 8.20.1). Files and `build.sh` are in `coq/`. Pull request 147 is
the deciding proof, and ours is a cross-check of it. How and why it works:
[`../recent-proofs/upstream-prs-143-146-dec10.md`](../recent-proofs/upstream-prs-143-146-dec10.md).

## What it does

**A base-4 countdown on a list of blocks, and an exact map for the whole run.** At the start of every tick the tape
reads `0^inf 1110 (111110)^n 1 A> [word] 0^inf`, with n even. Read in cell pairs `1b` -> b, the word is a bit string
made of blocks of v = `010` and the separators `0`, `10`, `001`, `1` (r, q, p, s). A tick is a borrow into the
separator after the first block, the timer:

- r -> q costs the block after it one;
- q -> p costs the block before it one;
- p -> s changes nothing;
- s -> r costs the block before one, gives the block after one, and passes the borrow on.

The w-block on the left grows by two copies per tick. When a borrow runs through every separator to the far end
(overflow), the list (n; x1, ..., xk) becomes (6; n+1, x1-1, x2-1, x3, ..., xk): the grown w-block becomes the new
timer. The [twin's README](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md) has the full rule set: the other phase of the tick, the
wall `0101 v^x`, the events, and the far end.

## The twin

The two machines write the same symbol at the same cell and move the same way at every one of the first 10^9 steps
(`holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/c/twin.c`). Their tick boundaries agree to 6·10^9 steps
(`c/rword.c`). State C of one is split between C and E of the other, according to the symbol under the head. The
correspondence lasts as long as three local patterns hold: after B reads 0 the next cell is 0, after D reads 0 it is
1, and after E reads 1 it is 1.

## The twins share a tape (proved, 5 December 2026)

**Proved in Lean, kernel only** (`lean/TwinTape.lean`; `#print axioms` lists only `propext` and `Quot.sound`):

```lean
theorem same_tape {n c} (h : steps n init = some c) :
    ∃ d, Twin.steps n Twin.init = some d ∧ d.l = c.l ∧ d.r = c.r ∧ paired c.st d.st = true
theorem twin_halts_imp : Twin.HaltsFromBlank → HaltsFromBlank
theorem halt_right_edge {n c} (h : steps n init = some c) (hs : step c = none) :
    c.st = .E ∧ c.r 0 = false ∧ tail c.r = TM.blank
```

* At every step this machine reaches from blank tape, the twin
  [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md) has the same tape, the same head position and the paired state.
* If the twin halts, this machine has halted first, while the two were still in step.
* This machine can halt only in E on a 0 with blank tape to the right of the head: at the right edge of the written
  tape, the far end of the countdown.

**How.** `Twin.lean` already had the lockstep up to the first *break*, a place where paired states act differently:
(C, C) reading 1, (C, F) reading 0 (the twin halts) and (E, C) reading 0 (this machine halts). `TwinProd.lean` runs
the pair as one machine with the seven paired states AA BB CC CF DD EC FE, halting at the three breaks
(`1RB1LE_1RC1RG_1LA---_---1RE_1RF0LB_---0RA_0LA1RD` with the states renamed A..G). A closed tape language with
windows of 7 cells (`TwinCert.lean`, from `bbtools.ctl`: 26 left windows, 49 right windows, 891 abstract
configurations) holds the product's whole run, and in it the only halt is EC reading 0 with only blank tape after the
head (`halt_only_EC`). Lean's kernel checks the closure with `decide +kernel` (about two minutes). The rest is
bookkeeping: product runs project to runs of both machines (`steps_proj`), and a halt of either machine where the
product still runs is a halt of the product.

Windows of 3 to 6 cells close too but allow the (C, C) break; 7 is the smallest width that excludes it. Widths 8 to
12 still allow EC reading 0 at the right edge (with left window `111110111…`), so this route does not decide the
machine. The converse of `twin_halts_imp` is open: when this machine halts, the twin is in C on a 0 and goes on (it
writes 1 and moves left into the tape).

Regenerate the certificate:

```sh
cd tools/py && python3 -m bbtools.ctl 1RB1LE_1RC1RG_1LA---_---1RE_1RF0LB_---0RA_0LA1RD 7 lean H157488.Prod TwinProd \
  | sed -e 's/(\.A,/(.AA,/g; s/(\.B,/(.BB,/g; s/(\.C,/(.CC,/g; s/(\.D,/(.CF,/g; s/(\.E,/(.DD,/g; s/(\.F,/(.EC,/g; s/(\.G,/(.FE,/g'
```
(then add the line naming the product's states under the title, as in the committed file).

## The map against the machine

`holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/macro.py`, given this machine's transitions, computes its
events by running this machine on cut copies. Over the first 6·10^9 steps it reproduces 22,198 of 22,198 tick
boundaries exactly: n, the word and the step count. 53 of the moves are events, each computed with two cuts that
agree.

## Rules proved in Lean (`lean/Rules.lean`, generated by `lean/rules.py`)

These are the same nine statements as for the twin, proved for this machine's transitions:

- `tick_r`, `tick_q`, `tick_p`, `tick_s`: the four ticks;
- `tick_w`, `tick_q2`, `tick_p1`: the wall cycle;
- `overflow_2`, `overflow_3`: overflow with two and three blocks.

## Status

**Open, the same as its twin.** Proved in Lean: the halting configurations, no halt in 10^7 steps
(`lean/Blank.lean`), and the nine rules (`lean/Rules.lean`). Checked against the machine: the map reproduces every
tick boundary of the first 6·10^9 steps. The far end and the long run of the map are in the twin's README.

## For later

- Proving the twin correspondence in Lean, which needs the three local patterns as an invariant. With it, every
  result about the twin transfers.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/lean/check.sh
T=holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD
gcc -O2 -o /tmp/rword $T/c/rword.c
/tmp/rword 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC 6000000000 | awk '$2%2==0' > /tmp/rows7.txt
python3 $T/py/check_macro.py 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC verify < /tmp/rows7.txt
gcc -O2 -o /tmp/twin $T/c/twin.c && /tmp/twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC 1000000000
```

## Countdown hunt: one run for both twins, to 2.2·10^73459 steps (21 November 2026)

**No halt in the first 2.2470778089·10^73459 steps, and no break with the twin** (trusted computation). The
correspondence with [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md)
is turned into one machine, the lockstep product (`py/ratrack.py twin` builds it from the two tables and checks it
step by step against both):

    1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE      states AA BB CC CE DD EF FC (the other machine's state first)

Every transition where the paired rows agree is kept; the three where they differ are halting: CC reads 1 (the
machines diverge), CE reads 0 (this machine halts, E0), FC reads 0 (the other halts). So up to the first break the
product writes the same tape as both machines, and a run of the product without a halt is a run of both, in step,
without a halt; a halt of this machine would show up as the product halting in CE. The region-memo accelerator
ran the product to step 2.2470778089·10^73459 without a halt. The run, the block list and the events it passed
(the top-level reset near 1.55·10^26352 steps: the far-end countdown ran out without a halt) are described in the
other machine's README. So the "observed, not proved" twin relation now holds, by an exact computation, for the
first 2.2·10^73459 steps; a proof for all steps still needs the three local patterns as an invariant.

```sh
python3 holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/py/ratrack.py twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC 1e6
python3 holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/py/ratrack.py test 1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE 6 2e9
```

## Pages

- [`pages/holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/explainer.html`](../../pages/holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/explainer.html)
- [`pages/holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/proof-status.html`](../../pages/holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same run as [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md) (observed, not proved).** At every one of the first 10^7 steps from blank tape the two machines have the same tape and the head on the same cell. Their tables differ, and no renaming of the states turns one into the other. While they run, the states pair up as A–A, B–B, C–C, C–F, D–D, E–C, F–E (this machine first), which is not one to one. Transitions not used in these steps: this machine never uses E0 and the other never uses F0. Lean proves (`lean/Twin.lean` here, `lock_or_break`, `not_halts_of_noBreak`) that the two runs have the same tape, the same head position and paired states up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`](../1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->

Era jumps in closed form (the base-4 digit model, both tick phases) are described in the twin's README
([1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md), section of 4 December 2026); they were checked on this machine's own transitions too.

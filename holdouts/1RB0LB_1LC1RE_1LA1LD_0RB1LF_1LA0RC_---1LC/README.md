# 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 24566.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1LC | 1RE |
| C | 1LA | 1LD |
| D | 0RB | 1LF |
| E | 1LA | 0RC |
| F | --- | 1LC |

## Status

**Open.** The macro structure below is read off long runs (heuristic: not yet stated as rules or proved); no
decision. Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.


## Decided upstream (10 December 2026): never halts

[busycoq pull request 151](https://github.com/ccz181078/busycoq/pull/151) (Alex Havrilla; upstream on 12 December 2026 as BB6 2c891f3 `verify/Sk1Class1_M5_Binary.v`, theorem `TM98.nonhalt`; not rebuilt here: native_check_eq) proves `nonhalt : ~ halts tm c0` (13,779 lines).
Compiled here on 10 December 2026 (Coq 8.20.1, BB6 e4a955c, 252 s, closed under the global context). It uses the engine of pull request 146 (tape as tokens with an odometer, the odometer cycle, a 6-cycle drain and a third-stage rule proved against the machine, block lengths tracked symbolically as base-3 power towers with residues modulo powers of 2, 3 and 5): a checked entry run of 631,912 accelerated steps reaches a five-counter configuration satisfying an invariant `InvM5`, and checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts.

## What it does

The tape is made almost entirely of one periodic pattern, the word `110101` read in different phases
(`011101`, `101110`, `111010`, `010111`, `101011`), cut into segments by short defects such as `1^3 (01)^3`,
`(1101)^3`, `1 (10)^3`. Late in the run: `1^4 (01)^3 (110101)^23 (1101)^3 (011101)^57 (110101)^9 (011101)^100 1
(101110)^149 1^3 (01)^3 (110101)^420 ...`. Each sweep moves the defects, so one segment loses a copy while its
neighbour gains one (`(011101)^101 ... (101110)^151` becomes `(011101)^100 ... (101110)^149`), and the last segment
grows by about 7 copies per sweep. The halt is F0, reached only if a defect
meets a pattern not yet seen.

## For later

Classify the defects (there seem to be about six kinds) and write how each moves per sweep; this is a
cellular-automaton-like bouncer and may admit a closed tape language once the defect grammar is known.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.071; right: sqrt,
exponent 0.502). After 1,000,000,000 steps: 49,167 cells visited (45 left of the
start, 38,381 right), 35,800 ones.

- right, step 970,110,412: `1^4 0 1 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 `
- right, step 985,778,694: `1^4 0 1 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1 0 1^3 `

## Deep exact run

No halt in the first 2.03x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 20,369,325,558,327,741,845. It is exact, and at this block size it agrees with the
direct simulator after 2,000,015,650 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Level tower: period skips with residues (4 December 2026, stack-family thread)

**No halt to more than 2^(2.6·10^45) right-end visits** (so more than 10^(7.8·10^44) steps) — a **heuristic** result
(exact regaccel between jumps, extrapolated period laws inside jumps, huge counts held by residues).

The mirrored table (as in the region-memo run above) has the same arrival structure as its E1 sibling
1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB (see that README, "Level tower"): at every right-end visit the timer k
places from the right end loses 2·4^(k−1) words, the front repeats a cycle of 15 visits and its big block grows as
F → 9F + c per period, and a run-out of a timer is followed by a reorganisation and a new timer about 9^(old
lifetime). `py/pskip.py` (copy of the sibling's) ran 600 s:
`python3 holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/py/pskip.py 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC 6 600 mirror cap=20000 res log=60 maxK2=10000000 vj`
and passed run-outs of timers of about 2^36, 2^149, 2^(2.4·10^36), 2^(1.3·10^37), 2^(2.6·10^45) words, with no halt,
no undecidable comparison and no failure (log: `/mnt/project-files/stackfam/stride-base4/logs/sib1.log`).

Checks: `py/pval.py ... 6 7000 4e6 mirror`: skip-run (3 jumps, 14,265 extrapolated arrivals) and plain regaccel give
the identical tape at arrival 14,619; `py/pval2.py ... 6 150000 3000 3000 mirror`: the residue run and the exact
skip-run agree at arrival 152,233 (9 jumps). What is not checked is the same as for the sibling (the extrapolation).

## Where a halt can come from: a timer born with 4 words (4 December 2026, level-tower thread)

Same table as 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB, and the same rule (trusted computation on perturbed
tapes, details in [its README](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/README.md)): **a run-out of the last
timer halts exactly when the timer next to it is left with 4 words.** Here, at arrival 12 of the mirrored run,
T_1 := a and T_2 := b blocks for a = 1..6, b = 1..29 halt exactly when b = 4a + 1. No remainder excludes it: newborn
last timers of every class mod 4 occur. Along the deep run (`births.py` with `mirror`, heuristic) the new last
timers were 25, 929, 31,253, 5,642,099 words, then 2^35, 2^44, 2^52, 2^127, 2^155, 2^2943 bits, then (by residues)
about 2^47,847,965, 2^1,489,679,320, 2^(1.4·10^12), 2^(1.6·10^14) and 2^(1.5·10^17). None is near 4, so none of these
run-outs could halt. A halt would need an exact coincidence between tower-sized numbers, which residues cannot rule out.

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/haltscreen.py 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC grid 12 25 1:7 1:30 mirror
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/births.py 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC 1300 /tmp/births.txt mirror
```

## Pages

- [`pages/holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/explainer.html`](../../pages/holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/explainer.html)
- [`pages/holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/proof-status.html`](../../pages/holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`](../1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/README.md): rename A→C, B→A, C→B, D→E, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->

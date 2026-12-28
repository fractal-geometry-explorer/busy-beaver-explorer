# 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---

bbchallenge id 69753. **It halts**, at step 47,162,564,222,853,064,997 (Lean theorem with `native_decide`, 25 December 2026). Group G01.
**Family:** Domain builder: a one-way cascade of cells.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 0LC | 0RA |
| C | 1LA | 1LD |
| D | 1LC | 0LE |
| E | 1RF | 0LF |
| F | 0RB | --- |

## What it does

The tape is a sequence of domains, each a periodic pattern (mostly built from `10`, `0111` and blocks of 1s), separated by walls that barely move. At the left end a block of 1s grows by about two cells per visit of the head until it is frozen into a domain of `10`s, and a new block starts. The right end grows by one cell at rare events (62 in 3·10^9 steps).

### Domains and walls

![defect picture](../../pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/defects.png)

One row every 2 visits of the head to the left end, in state E (time runs down), 6·10^7 steps; grey where the tape repeats with period 4, dark where it does not. Vertical lines are walls between domains.

The tape is made of stretches of different repeating patterns (domains) separated by walls that stay in place. At the left end, a block of 1s grows by about two cells per visit of the head; at some moment the whole block is turned into a domain of `10`s (the grey wedges) and a new block starts. The domains are then rewritten by later sweeps into other patterns (dark), while their walls stay put. The right end grows by one cell at rare events.

A halt needs F reading 1. It happens far to the left (next section), and looks like two walls meeting in the wrong way (an observation, not proved).

## Why it halts

**The tape is a one-way cascade.** When the head enters a cell from the right, it comes back to the right in a state fixed in advance: a
visit in state A comes back in B, C in A, D in B, F in B, and E in F (the cell held 0) or B (it held 1). So the right side learns nothing
about the left, and each cell turns the word of visits (letters) it receives into the word it passes on:

| the cell holds | A | C | D | E | F |
|---|---|---|---|---|---|
| 0 | becomes 1, nothing | A | becomes 1, CAC | becomes 1, nothing | nothing |
| 1 | AC | becomes 0, D | left neighbour 0: becomes 0, E; left neighbour 1: EC | FC | **halt** |

**The run.** The right part of the tape (the start cell and everything right of it) sends 2156 letters to the left before the halt, in
387,408 of its own steps. A blank block of 2^S cells is a binary tree with shared subtrees, and a table holds what each tree does with a
letter repeated 2^j times (`c/cascade.cpp`). The word passes 109 blocks and makes F read a 1 in the next one, 2^30 cells that start
5,368,709,120 cells left of the start. The first 2155 letters alone do not halt.

**The proof.** `lean/Cascade.lean` proves the table above, `lean/Fast.lean` that the table method is sound whatever guesses it is given,
`lean/Source.lean` the part right of the start (all kernel). `lean/blocks/` evaluates the 113 blocks (the last three show that the letters
sent on before the halt come back) and `lean/Halts.lean` puts them together: `halts : HaltsFromBlank`. These 114 evaluations use
`native_decide`, so they rest on Lean's compiler as well as on its kernel.

**The halting step** is number 47,162,564,222,853,064,997 (47,162,564,222,852,677,589 left of the start, 387,408 at the start and right of
it). This count is made by `cascade exact` and is not part of the Lean proof; it agrees with direct runs wherever they can be compared.

**The proof in Coq** (busycoq pull request 164, https://github.com/ccz181078/busycoq/pull/164, opened 28 December 2026, not merged) is a
second, separate one: `verify/M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.v`, 474 lines, `halt : halts tm0 c0`, no axioms, about 3 minutes
of `vm_compute` in Coq 8.20.1. It works on the mirrored machine and keeps the word as runs of `DD` and rotations of `CACE`. When the shape
of the word recurs, one symbolic pass over the period justifies a jump; 133 jumps cover the 6,429,619,609 blank cells before the halt.

## What is established

| level | claim | where |
|---|---|---|
| native | **It halts from blank tape.** The 113 blocks and the right part are evaluated by compiled Lean code; everything else is checked by the kernel. | `halts`, `lean/Halts.lean`; `lean/check_halt.sh` |
| kernel | **It halts from blank tape, second proof, in Coq, with no axioms.** The run is evaluated by Coq's kernel (`vm_compute`). | `halt`, busycoq pull request 164 (not merged) |
| kernel | **One-way cascade, and the soundness of the fast evaluator.** | `lean/Cascade.lean`, `lean/Fast.lean`, `lean/Source.lean` |
| trusted | **The halting step is 47,162,564,222,853,064,997.** | `c/cascade.cpp`, `py/steps.py` |
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 49,910 cells have been visited and 35,869 of them hold a 1. | `holdouts/triage.json` |
| kernel | **Sweeps over 10s.** B crosses `(10)^n` to the right in 2n steps, turning it into `(01)^n`; C crosses it to the left with a 1 ahead in 2n steps, turning it into ones. | `b_shift`, `c_fill`, `lean/Rules.lean` |
| trusted | **Rare events at the right end.** Up to 3·10^9 steps the right end grows 62 times (at 9176, 13365, 18394, …, 2173474752, 2810209489), and its position moves from 42 to 70 cells right of the start between 7.6·10^6 and 1.9·10^9 steps. | `py/analyse.py records` |
| heuristic | **Domains with frozen walls.** In the defect picture (period 4) the tape is cut into regions by vertical, i.e. stationary, walls; new regions are born at the left end with lengths that grow from one to the next. | the picture `pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/defects.png` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a bouncer-like shape) (fitted exponent 0.512). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.09). | `tools/py/bbtools/triage.py` |

Levels: kernel = checked by Lean's kernel (or Coq's, where stated); native = Lean with `native_decide`; trusted = a computation in this repository (C or Python) that is not formally verified; heuristic = an argument or an observation of pictures, not a proof.

## Further work

The halting step is counted by a program only; neither proof contains it.

## First look

Growth class **exp/sqrt** (left: sqrt, exponent 0.512; right: exp,
exponent 0.09). After 1,000,000,000 steps: 49,910 cells visited (36,650 left of the
start, 65 right), 35,869 ones.

- left, step 971,487,092: `D>0 1^2367 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0`
- left, step 987,131,016: `D>0 1^3139 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0`
- right, step 832,367,993: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 920,769,226: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Files

- `c/cascade.cpp`: the exact compressed run (modes `word`, `run`, `exact`, `probe`; usage at the top of the file); `c/direct.cpp`: the same
  cascade cell by cell, for comparison.
- `py/gen_blocks.py`: writes `lean/Words.lean`, `lean/blocks/` and `lean/Halts.lean`; `py/steps.py`: the steps of the right part and the comparison with the raw machine.
- `lean/Rules.lean`: the shift rules, generated by `py/rules.py` with `bbtools.symtm.prove` (shared helper: `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/sweeps.py`).
- `py/analyse.py image`: the defect picture `pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/defects.png`; `py/analyse.py records`: the bursts of growth at the slow end (up to 3·10^9 steps, several minutes).

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 24 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 1 two left, 1 left, 1 under the head.

## Pages

- [`pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/explainer.html`](../../pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/explainer.html)
- [`pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/proof-status.html`](../../pages/holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/lean/check.sh
holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/lean/check_halt.sh      # the halt; a few minutes
python3 holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/py/rules.py && git diff --exit-code holdouts/1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/lean/Rules.lean
```

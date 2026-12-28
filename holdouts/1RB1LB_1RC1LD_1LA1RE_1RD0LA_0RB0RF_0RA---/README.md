# 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---

bbchallenge id 126070. One of the six-state holdouts. Analyzed by hand (group G02), partly.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LB |
| B | 1RC | 1LD |
| C | 1LA | 1RE |
| D | 1RD | 0LA |
| E | 0RB | 0RF |
| F | 0RA | --- |

## What it does (observed)

With a = `110`, the visits of the head (A, reading 0) to the left end:

    6,250,987      A>0 a^7 1 0 1 0 a^1080 1
    32,338,359     A>0 a 1 0 1 0 a^2457 1
    73,227,424     A>0 a^3 1 0 1 0 a^3690 1
    373,255,331    A>0 a^8325 1
    841,543,081    A>0 a 1 0 1 0 a^12492 1
    4,268,612,169  A>0 a 1 0 a^2 1 0 a^28122 1

N grows by 1.5 (or 1.5^2 when a visit is skipped): a **Collatz-like 3n/2 map** on the run of 110, with a short
left word (counts 1-7) that changes at each visit, as in `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`.

## Lean

`lean/Rules.lean` (from `py/rules.py`): eleven shift rules over 1- to 3-cell words.

## Halting

Only F1 halts. Open. n-gram CPS (widths 3..7) fails; no halt in 10^10 steps (C, `ev`). `bbtools.cycles` (K = 2, 3)
makes no jumps within 100 s.

## Notes for later

* Choose a sample inside the sweep that recurs every time (as `K(P, m)` for the 3n/2 machine above), measure the map
  for small N and each left word, check it is affine in N, and find the left words that lead to F1.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state C reading 1 with only 0s to its right. Read leftwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m modulo 1 or 2 (the smallest modulus that works for the context)) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (39 events) the class map predicts the next event in all 27 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA--- R C 1 check 3e9`
- **325,831 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 33,625 of the run (A = `(empty)`, U = `110`, m = 85, B = `1^3`): 325,831 rounds without meeting a halting class; m then has 95,306 bits (about 10^57,380 steps of the machine). 226 distinct contexts occur, the longest of 4,246 cells. The iteration stops there, at a context too large for the six simulations (a second long block has formed); this is a limit of the tool, not an event of the machine. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA--- R C 1 orbit 325831`
- **No halting class among 530 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 530 contexts expanded, 530 found, to depth 186. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. 36 contexts longer than 300 cells were not expanded. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA--- R C 1 bfs 530`

## Pages

- [`pages/holdouts/1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/explainer.html`](../../pages/holdouts/1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/explainer.html)
- [`pages/holdouts/1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/proof-status.html`](../../pages/holdouts/1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/lean/check.sh
```

## The run as a list of numbers, and where the real reduction is (24 December 2026)

The strongest result for this machine is in the folder of its sister `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`: the step map and the stack of counters,
proved in Lean for both sisters (`lean/Siblings.lean`, section "The same reduction for two same-table siblings"). This
section is an independent check made without it, with a general tool; it adds no proof.

`py/prefixwalk.py` learns the map of a run as (prefix, main block M) from big-number simulation, for any machine whose
tape has one dominant periodic block.

- **List form.** At a stage (head in state A on the blank left of the tape) the gaps are all single 0s and the runs of 1s
  read from the head are `2^n1 1 1 2^n2 1 1 ... 2^nk 1`; write `[n1, ..., nk]`. One round takes `[n]` to `[(3n+14)/2]` for n
  even, `[n]` to B`[(3n+9)/2]` for n odd (B: state B, with an extra `1 2 1` at the head), and for b odd `[a, b]` to
  `[(3a+3)/2, (3b-a+10)/2]` (a odd) or B`[(3a-2)/2, (3b-a+11)/2]` (a even). For b even the blocks merge. Checked against
  direct simulation on 852 lists (`lists 30`: 4 <= n < 120; 2 <= a < 30, 5 <= b < 60, 3b > a + 6).
- **Agreement with the true runs** (trusted computation). The learned map agrees with the run at every stage compared until
  M has 5,000 digits: 28,383 stages here, 28,382 for `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`, 28,385 for
  `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` (`orbit`). The map alone, taken to 30,000 digits (170,346 stages each), meets no halting class (`iterate`).
- **All remainders.** 5,139 classes of M on 1,199 prefixes, none halts; 3 classes ended without an answer (step limit).
  Over all these paths the prefix is at most about 14 cells (15 for the shortest) per unit of growth of M (`search`).
- **What a halt needs.** With b odd the ratio b/a drops by about 1/3 per round and otherwise stays, so a prefix block
  catches up with M only after about 3 M/a odd values in a row. This is the "odd run of a pair" of the sister's notes, and the obstacle
  is the same 2-adic statement. Halting lists exist, for example `[12, 18, 12, 20, 6, 2]` (after 8,298 steps); in it the
  last block is not the largest.

## No halt in 10^100,000,000 steps, proved (28 December 2026)

`H126070.no_halt_walk` in `lean/WalkRunC.lean` of [`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`](../1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/README.md). A step of the
integer model takes the block of N copies to 3N/2 and a constant and rewrites the wall. The new wall and the constant depend only on the parity of N and on the wall. So the
last binary digits of N decide many steps, whatever its other digits are, and `tools/lean/TM/RadixWalk.lean` makes them at once, with every check the reduction asks for.
The block then gets longer than 10^100,000,000 copies, which takes at least as many steps to reach. Compiled evaluation (`native_decide`, 6 minutes,
`lean/check_walk.sh WalkRunC.lean`). It says nothing about later steps.

## No halt in 10^528,000 steps, proved (27 December 2026)

`H126070.no_halt_long` in `lean/ModelLongC.lean` of [`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`](../1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/README.md): Lean runs the integer model of the shared
table for 3,000,000 steps from this machine's start, with every check the reduction asks for. The block of copies of 110 then reaches more
than 10^528,000 cells from the head, which takes at least that many steps. Compiled evaluation (`native_decide`, about nine minutes,
`lean/check_model_long.sh ModelLongC.lean`). It says nothing about later steps.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`](../1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/README.md): rename A→C, B→A, C→B, D→F, E→D, F→E; it is this table started in state B
- [`1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`](../1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->

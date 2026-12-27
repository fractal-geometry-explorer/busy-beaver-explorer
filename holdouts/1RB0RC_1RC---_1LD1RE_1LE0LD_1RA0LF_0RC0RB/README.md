# 1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 16925. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RC |
| B | 1RC | --- |
| C | 1LD | 1RE |
| D | 1LE | 0LD |
| E | 1RA | 0LF |
| F | 0RC | 0RB |

## What it does

Each time the head is in E on a 0 at the left end, with `a = 10`, `b = 110`, `c = 1110`, the tape is a run of X
ones and a stack `0000 a^s1 b a^s2 b ...` (possibly empty):

    step 17,557,542:  E>0 1^1072 c 0000 a^534 1
                      E>0 1^536 c 0000 a^268 b a^533 1
                      E>0 1^268 c 0000 a^134 b a^267 b a^533 1
                      E>0 1^134 c 0000 a^67 b a^133 b a^267 b a^533 1

The stack map (observed at the 69 samples to 2.9·10^10 steps):

| case | next sample |
|---|---|
| stack non-empty, X ≡ 0 (mod 4) | X' = X/2, push X/4, old top − 1 (every case) |
| empty, X ≡ 0 (mod 4) | X' = 3X/2 + 2, empty (20 of 20 empty cases from X = 18 on, with the next row) |
| empty, X ≡ 2 (mod 4) | X' = X/2 + 3, stack [(X−2)/4] |
| non-empty, X ≡ 2 (mod 4) | fold into a larger X; one entry s: X' = X + 3s + 5 (12118 [6057] → 30294); general rule not decoded |

Sweeps across the whole tape make the square-root side; the samples get rarer as X grows (logarithmic side).

## Status

Open. The only halt is B reading a 1; B follows F reading a 1 (about 1.25·10^8 times in 10^9 steps) or A reading a
0, and has always read a 0.

- Lean, kernel: five shift rules (`lean/Rules.lean`); halting configurations, 10^4 steps (`lean/Blank.lean`).
  `native_decide`: 10^7 steps.
- Computed: no halt in 10^10 steps (`tools/c/tmrun.c`); `bbtools.ctl` K = 2..7 allows a halt; n-gram CPS fails.

## Notes for later

- Decode the fold with two or more entries (X ≡ 2 mod 4). The one-entry fold is now exact (below); with more
  entries the head runs a nested zigzag in the middle of the tape, two inner loops per entry, and the result depends
  on the parities of the entries in a way not yet fitted. With the whole map, look for the configurations that put F
  on `11`.

## The stack rules, checked on a grid (27 December 2026)

`py/stack_rules.py` starts the machine from a sample and reads the next one. With X = 4n or 4m + 2:

| case | next sample |
|---|---|
| push: X = 4n, stack non-empty | X/2, stack [n, s1 − 1, s2, ...] |
| grow: X = 4n, empty | 6n + 2, empty |
| split: X = 4n + 2, empty | 2n + 4, stack [n] |
| fold, one entry s (tail 1): s odd | 2s + 6m + 6, empty |
| fold, one entry s (tail 1): s even | 2s + 2m + 12, stack [m − 2] |

All 9,694 cases with X up to 300 (s up to 2m + 19 for the fold) agree; the README's 12118 [6057] → 30294 is the
odd case. These are checks on the machine, not proofs: each rule contains inner loops (the run of ones is halved by a
zigzag), which `bbtools.symtm` cannot cross in one symbolic run, and `tools/ruledraft/itersym.py` stops on them.
The machine is decided anyway (busycoq pull request 55); this only fills in the map.

## Pages

- [`pages/holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/explainer.html`](../../pages/holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/explainer.html)
- [`pages/holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/proof-status.html`](../../pages/holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/lean/check.sh
python3 holdouts/1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB/py/stack_rules.py 100   # the stack rules on a grid, seconds
```

# The stage pair halts together, unless one tape shape turns up

**Result.** Let X be `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` and Y be `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`.
Lean, kernel only, no `native_decide`, no `sorry`:

```lean
theorem StagePair.halts_iff_of_not_exit (h : ¬ Exit) : H64715.HaltsFromBlank ↔ H22247.HaltsFromBlank
```

`Exit` says that X, started on blank tape, at some step stands in F on a 0 with two more 0s on its left. X enters F only
from D reading 1, so this means: X reads a 1 in D with three 0s on its left. **Whether that ever happens is open.** It is
the only thing between this result and a plain equivalence. Neither machine is decided. `#print axioms` lists `propext`,
`Classical.choice` and `Quot.sound`.

The hypothesis is about X alone and can be tested on its own run. It did not happen in the first 3·10^9 steps of X
(a direct run), nor at any of about 1.7 million visits of D to a 1 in runs from random events of the chain layout
(20,000 steps each). Both are observations.

## Why it holds

The tables are different in most entries, yet the two runs keep returning to the same tape. X takes about 1.12 times as
many steps. Put both on one tape with four symbols: 0 and 1 where they agree, x where X has a 1 and Y a 0, y where X
has a 0 and Y a 1. The joint machine J has 31 rules (`py/joint.py`). Each replaces a short word around the head and stands
for some steps of X and some of Y, after which both heads are on the same cell again:

* most rules are one step of each machine;
* the others are short detours that only one of them makes, such as `EA 0[0]`, where X takes 3 steps and Y takes 1, or
  `EA [0]0`, where X takes 1 and Y 3;
* the longest is `BB y01[y]x10y`, 17 steps of X and 1 of Y.

The state of J is a pair, X's state first. The first rule that fits is used, so the order matters: the same place can
often be passed in two ways, and one of them leaves the heads apart for good.

J's run stays in a closed tape language (`lean/Cert.lean`): 97 allowed words of 5 cells on the left, 62 of 6 cells on the
right, and 1,160 windows of 4 + 1 + 5 cells around the head. In every window but 40 a rule fits and keeps the
language. In the other 40, J stands in FA:

* 32 windows read a 1. X in F and Y in A both halt there.
* 8 windows read a 0 with two more 0s on the left. This is `Exit`. From there X goes right and Y goes left, and no rule
  of bounded length was found that brings them together again.

So if J never stops, neither machine halts; if it stops on a 1, both halt; otherwise X has met `Exit` (`trichotomy`).

Longer windows (up to 8 + 1 + 8 cells) do not exclude `Exit`, and the searches for a finite automaton that keeps X away
from three 0s before a 1 in D did not close either. A proof has to use the counters of the chain.

## What transfers

A rule of J is at least one step of each machine and at most 17 of X or 9 of Y. Until `Exit`, a run of either machine
without a halt for m steps gives a run of the other without a halt for at least m/17 steps, less one rule. The lemma
`StageChanges` that is missing for X would decide X; with `¬ Exit` it would decide Y as well.

The other machines with this table shape are not covered. The blank-tape runs of
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` and `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` stop meeting after step
169,458, so this method does not apply to them.

## Files

* `lean/Joint.lean`: rules on a four-symbol tape and the closed-language checker, for any pair of machines.
* `lean/Cert.lean`: the rules and the language, written by `py/joint.py lean`.
* `lean/Pair.lean`: every rule is a run of X and of Y (`rules_X`, `rules_Y`), the check (`cert_ok`), the theorems.
* `lean/M64715.lean`, `lean/M22247.lean`: the two tables, copies of the `Machine.lean` of their folders.

```sh
holdouts/stage-pair/lean/check.sh                        # about 40 s
python3 holdouts/stage-pair/py/joint.py close            # the language, 4 cells left and 5 right
python3 holdouts/stage-pair/py/joint.py run 300000       # J from blank tape, compared with direct runs of X and Y
```

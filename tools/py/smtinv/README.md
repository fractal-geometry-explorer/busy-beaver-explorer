# smtinv: inductive invariants by SMT (brainstorm-50 item 14, 23 December 2026)

`budgetlp` finds **one** linear potential, and the facts around it (`g >= 92`, `H >= 4`, which slope to pin) have
to be written by hand. `smtinv` finds the whole statement: a **conjunction of linear inequalities and residue
conditions, split into classes**, that a counter program keeps and that excludes its bad regions. It learns from
runs of the program (positive states) and from the solver's counterexamples, and it uses Z3 (`pip install
z3-solver`; tested with 5.5.0) for every question. Results: `holdouts/recent-proofs/followup/smt-invariants.md`.

Run from `tools/py`: `python3 -m smtinv.selftest` (about 25 s; also needs numpy and scipy for the budgetlp
example).

## The input

A counter program: integer variables, control locations, guarded rules with affine updates (division and
remainder by constants are allowed), optional fresh inputs, start points or start regions, bad regions.

```python
from smtinv import Prog, synthesize, lean
P = Prog(["x", "y", "t"])
P.init({"x": 0, "y": 0, "t": 0})
P.rule("up", "t % 3 == 0", {"x": "x + 2", "y": "y + 1", "t": "t + 3"})
P.rule("dn", True,          {"x": "x + 1", "y": "y + 2", "t": "t + 3"})
P.bad("low", "x >= 10, y >= 10, t <= 19")
r = synthesize(P)                      # r.status, r.inv.pretty(), r.learned
open("Inv.lean", "w").write(lean.export(P, r.inv, "Demo")[0])
```

`from_system(S, bad, init)` takes a budgetlp `System` as it is, so every budgetlp rule file is also an smtinv
input. `from_chc(name)` takes an entry of `tools/chc/maps.py`. `synthesize(P, samples=[(loc, point), ...])` with
a program that has no rules works on recorded states alone and returns a *candidate* (see below).

## The shape of the invariant

At each location:

- **residue atoms** `e mod m in R`, for each variable and each modulus the program mentions (or `mods=`);
- a **class split** by a key: residues `e mod m`, and small values (`e = 0, 1, ..., T-1` or `e >= T`) of the
  variables the program compares with small constants. A class that is never reached is excluded. The split is
  how disjunctions enter ("`b >= 3`, unless `a = b = 1` and `c >= 1`"), and one constant per class is budgetlp's
  residue credit;
- per reached class, **linear inequalities** `d.x + c >= 0` over a list of directions: the units, the linear
  terms of the guards and bad regions, and directions found in step 3.

## How it searches

1. **Runs.** The program is run from its start (random choices for inputs). A run that reaches a bad region is a
   real counterexample and is returned (`bad-reachable`). Directions whose minimum still drifts at the end of
   the run are dropped.
2. **Fixpoint** (`engine.py`). Start from the tightest invariant of the shape that holds on the run. Ask Z3 for
   a counterexample to induction (a step from inside to outside) and weaken what it violates: add the residue,
   open the class, or move an inequality to the exact bound of that step (Z3 Optimize), dropping it if there
   is no bound or after `widen` moves. This only weakens, so it ends, with an inductive invariant.
3. **New inequalities** (`farkas.py`), if bad states are still inside. Look for K new inequalities with integer
   slopes in [-B, B] and one constant per class that are inductive together with the fixpoint and contradict
   every bad region. For fixed classes each requirement is an implication between linear constraints, so it has
   a Farkas certificate; the multipliers on the new inequalities themselves are restricted to 0 or 1 (`mus=`)
   and written with if-then-else, which leaves linear arithmetic with boolean choices. The run's states must
   satisfy the new inequalities, which prunes the search. K = 1 is budgetlp's rule mode; K = 2 finds, for
   example, both halves of an equation the program never states. Smallest (K, B) first.
4. **Check** (`engine.check`). The result is written out as plain formulas and start, every rule and every bad
   region are checked again with fresh solvers. `lean.export` writes the same checks as Lean 4 lemmas (core
   Lean, `omega`), one linear goal each.

What counts as proved: a `status == "invariant"` result is a Z3 result. It becomes a proof when the Lean file
compiles, and it is a statement about the counter program, so it says something about a machine only as far as
the program is proved faithful to it.

`status == "none"` returns the best invariant found and bad states it still contains (`r.bad_inside`); those
are the states a finer key, a larger B, or a different abstraction has to remove. `status == "candidate"` (no
rules, recorded states only) is the tightest statement of this shape that holds on the record and excludes the
bad regions: a target to prove, nothing more.

## Backward walk (`backwalk.py`, 24 December 2026)

When `status == "none"`, `backwalk(P, r.inv)` walks back from the bad regions inside the invariant that was found:
layer j holds the states that reach a bad region in j rules, minus earlier layers. If a layer is empty and no start
state is in the regions (`closed`), the bad regions are unreachable: the invariant minus the regions is inductive, and
`recheck` checks that with fresh solvers. If it stays `open`, a layer with one region is a gateway that every longer
bad run passes (`narrow()`), a sharper halting criterion to prove in Lean (made by hand for `halts_iff_Ef10`,
`lean/Ten.lean` of 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD). Rules with fresh inputs are refused. On the 45 Lean
counter maps nothing closes: `holdouts/recent-proofs/followup/smt-backward-walk.md`.

## Options worth knowing

`key=[({"z": 1}, 3), ({"a": 1}, "cap", 4)]` sets the class split by hand (default: read off the program),
`dirs=[{"x": 1, "y": -2}]` adds directions, `fixed={"M": -1}` pins a slope in the new inequalities, `Kmax`,
`Bmax`, `mus=(0, 1, 2)`, `time_limit` (seconds), `steps`/`seeds` (runs), `cap` (largest constant that gets its
own classes, default 6). `spacer.solve(P, seconds)` asks Z3's Spacer the same question, for comparison.

## Limits

- The shape is fixed: no invariant that needs residues to every modulus, digits of a counter, or a product of
  two variables. The exact Collatz-like maps of `tools/chc/maps.py` have none (see the results note).
- Integers are relaxed to rationals in step 3, and guard parts that are not linear are dropped there, so step 3
  can miss an inequality that needs integer reasoning beyond the class constants. Steps 2 and 4 are exact.
- The class count multiplies. Above a few hundred reached classes the fixpoint gets slow (the `Good` control:
  53 classes, 13 s), and the Lean file grows with classes times inequalities.

## Files

`prog.py` (programs, concrete runs, adapters), `engine.py` (invariant data, fixpoint, independent check),
`farkas.py` (new inequalities), `synth.py` (the loop), `lean.py` (Lean export), `spacer.py` (Horn clauses for
Spacer), `backwalk.py` (backward walk), `selftest.py`, `examples/table.py` (the validation table).

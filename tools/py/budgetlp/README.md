# budgetlp: automatic budget and potential finder (brainstorm-30 item 8, 21 December 2026)

busycoq PR 157's `Block` budget and PR 158's `Tail` inequality were both found by hand. This package finds such
numbers automatically: linear budgets, potentials and ranking functions over *recorded events* or over
*symbolic rules*, by linear programming (HiGHS through scipy). The LP is only the search. Every answer is
rounded to integers and checked again with exact rational arithmetic (`exact.py`, a small Fraction simplex).
When no budget exists, it returns a certificate of that: a weighted set of rule cases or recorded steps
that no weights can pay for. That set is the counterexample shape.

Requires numpy and scipy (`pip install numpy scipy`). Run from `tools/py`: `python3 -m budgetlp.selftest`
(about 5 s).

## Two modes

**Rule mode** (`rules.py`). This is the one that proves things. You describe the event map as guarded
affine rules over integer variables, with optional fresh inputs (for example "the inner call returns some
g' with g' = 3H + 4") and residue conditions:

```python
from budgetlp import System, synthesize, verify, explain, ranking, lean, key_by
S = System(["M", "g", "z", "H"], mod=3, track=["z", "H"], controls=["item"])
S.fact("M >= 500", assume=True)           # parameter, assumed
S.fact("g >= 92")                         # checked to be invariant too
S.rule("E1", guard=["z >= 3*g + 13"], update={"g": "3*g + 4", "z": "z - 3*g - 10"})
S.rule("E2", inputs=["gp"], guard=[..., "gp == 3*H + 4"], update={...}, when=lambda r: r["z"] == 0)
B = synthesize(S, bad=[("item", None, ["z + H <= 3*g - 2"])], init=[...], key=key_by("z", "H", system=S),
               fix={"M": -1})
```

The tracked variables are split by residue mod N. The budget is `a.x + c(location) >= 0`, with slopes shared
by all locations and an offset per location (or per `key(location)`). The offset is the residue credit, PR
158's `phi`. For each rule instance, the condition "guard, facts and B_src imply B_dst(x')" is encoded with
the affine Farkas lemma. The multiplier on B_src is fixed to 1, or chosen as 0 or 1 per rule by MILP
(`lam="auto"` tries both). The bad regions must imply B <= -1, and the start points must satisfy B. Then:

- `verify(S, budgets, bad, init)` checks the whole conjunction exactly. It finds fresh Farkas multipliers by
  exact simplex and also checks that the budget is not vacuous. Integer variables are relaxed to
  rationals, which is sound.
- `explain(...)` runs the elastic LP. It lists the bad regions or rule instances that would have to be
  violated, with their Farkas weights.
- `ranking(S, rules=[...])` finds a linear ranking function: each listed rule drops it by at least 1 and it
  stays at least 0. This is the termination half of a phase lemma.
- `lean(S, budgets)` writes one Lean 4 lemma per (rule instance, inequality), each closed by `omega`.

**Trace mode** (`trace.py`). This one is for discovery. A trace is a list of steps `(kind, before, after)`,
where each side is a dict of integer features computed at an event. The features are whatever you choose:
counters, gaps, `2^|word|`, indicators.

- `potential(steps, names, mode)` finds weights w such that every step of a kind changes `w.x` as asked
  (`'<=0'`, `'<0'`, `'>=0'`, `'>0'`, `'=0'`), optionally with `w.x >= 0` at every state. If there are none,
  it prints an **exact Farkas certificate**: recorded steps with rational multiplicities whose feature
  changes sum to exactly 0. No weights can make all of them decrease.
- `lex_ranking(steps, names)` builds a lexicographic linear ranking level by level.
- `separate(points, names, bad_cons, bad_points)` finds one inequality that holds at every recorded point and
  fails on a bad polyhedron.
- `fit_rules(steps, names, mod, track)` fits an exact affine map per kind, split by residues when needed,
  learns guards from the samples, and returns a `System` for rule mode. The learned guards are only as good
  as the samples, so a budget found this way is a candidate until the rules are proved.

Traces of 10^5 to 10^6 steps are fine. Rows are deduplicated by (kind, change), and cutting planes add any
row that the LP subset missed. The final check is exact on every step.

## Validation: PR 158 rediscovered (`examples/pr158.py`)

The input is the four `iCall` cases that matter for the tail: E1, and E2 with `e = 4` (z = 0 mod 3) or
`e = 12` (z = 2 mod 3), each with the three normal returns `g' = 3H + 4, 3H - 4, 3H - 12`. The bad region is
the overflow `z + H < go + 3`, and the parameter is `M >= 500`. Only the slope of M is fixed. In under a
second the LP returns

    -M - 3g - 2z + H + c(z mod 3, H mod 3) >= 0

These are exactly PR 158's slopes (`M + 3g + 2z <= H + phi`). The credit it finds, relative to its
minimum, is `c = 8` at (z, H) mod 3 = (0,0), (1,2), (2,0), `c = 16` at (1,0), and 0 elsewhere. That equals
PR 158's `phi = 8[H = 0] + 8[z = 1]` except at (1,1), where it needs 0 instead of 8, so it is slightly
tighter. Exact check: 96 implications, 0 failures. `lean()` writes the 81 rule-instance lemmas, and Lean
4.34 accepts all of them with `omega` (2.7 s). If z's slope is forced to 0, `explain` points at E1 as the
case that cannot be paid for.

## First customers (21 December)

- **F05 drift window: the eight item-5 marker counters and the receding F05-core pair**
  (`examples/f05_drift.py`). No linear budget on adjacent blocks (x, y) = (b(i), b(i+1)) keeps the run out
  of the strip |y − 5x| <= 10, for any of the ten machines. The recorded pairs have drifts of both signs,
  and the script prints two recorded pairs whose exact convex mix has drift 0, for every machine and for
  the block indices (1,2) and (2,3). So a size potential has to be *disjunctive*. Late in the run (after
  left-end event 30) the sign pattern by block index is frozen for several machines, for example `+--+--`
  for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`. Per index, a one-sided inequality then holds on the
  record (index 1: `y - 5x >= 2001`; index 4: `y - 5x >= 11`). The form to prove is therefore "control
  location = drift sign pattern" in rule mode, and it needs the merge and birth rules as affine cases.
  That is the open drift question itself, now stated as an LP-shaped target.
- **Manchester counters** (`1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` group, wall phases;
  `/mnt/project-files/budget-invariant/stack/pev_7.pkl`, 125,951 phase events). The phase-termination
  measure was tried with features such as queue length, queue sum, zeros, r1, stack depth and the top
  levels. No linear ranking exists: the exact certificates are cycles of 5 to 11 recorded event changes
  that sum to 0. For example, with (L, Rsum, Z, r1), the cycle is 4965 × (−1, −1, −1, +9) + 4499 × (+1, +3,
  +1, −2) + 712 × (−1, −48, 0, −43) + 466 × (−1, −12, +1, −10) + 411 × (+4, +76, 0, −1) = 0. The lexicographic
  search finds no first level on the 10-feature set either. Phase termination needs a measure on the
  queue word (per-entry hits still to come), not a fixed feature vector. That agrees with the
  NOTES.md conclusion that the budget is per entry.
- **G10 fuel = gap + 1**: not attempted in this session. The hook is the bounce in
  `holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py`. Log (stage, fuel f, gap c, the
  right movers) at each bounce as a trace, then `separate` or `fit_rules` it.

## Batch over the Lean counter maps (`batch/`, 23 December)

`batch/` reads 45 counter maps straight from the holdouts' Lean files, turns each into rules and asks for a
potential that excludes the halting cases, at residue moduli up to 6. None exists in this form; see
`batch/README.md` and `holdouts/recent-proofs/followup/budgetlp-batch-dec23.md`. For that use `synthesize`
and `verify` take `allow_empty=True`, which accepts a budget that is unsatisfiable at some locations (the run
from the start points never visits them).

## Files

`lin.py` (linear expressions), `lp.py` (named LP/MILP and the elastic explanation), `exact.py` (Fraction
simplex), `rules.py`, `trace.py`, `examples/pr158.py`, `examples/f05_drift.py`, `selftest.py`.

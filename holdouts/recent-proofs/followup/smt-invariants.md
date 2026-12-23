# smt-invariants: inductive invariants of counter programs by Z3 (23 December 2026)

Item 14 of `notes/brainstorm-50-dec23.md`: generalise `budgetlp` from one linear potential to conjunctions of
linear inequalities and residues, learned from runs and counterexamples. **Result: a working tool
(`tools/py/smtinv`), checked on four problems whose answer is known, and no new invariant for any machine.**
Evidence level: computed. Each invariant below is a Z3 result whose generated Lean lemmas compile (core Lean
4.34, `omega`); they are statements about counter programs that Lean files elsewhere already relate to the
machines, and nothing here changes a machine's status.

## What the tool does

Input: a counter program (guarded affine rules, residue tests, fresh inputs, start, bad regions). Output: at each
location a set of residue conditions and, per class of a split by residues and small values, a conjunction of
linear inequalities, such that the whole statement is inductive and excludes the bad regions. It gets there in
three steps (details in `tools/py/smtinv/README.md`): run the program and take the tightest statement of that
shape that holds on the run; weaken it by Z3's counterexamples to induction until it is inductive; if bad states
remain inside, ask Z3 for up to K new inequalities with small integer slopes and one constant per class, through
Farkas' lemma. The answer is then re-checked with fresh solvers and exported as Lean lemmas.

## Runs

Z3 5.5.0, 4 cores, 60 s per program and per solver. `python3 -m smtinv.examples.table 60 --lean DIR` from
`tools/py` reproduces the table. Spacer is Z3's Horn solver on the same program (`smtinv/spacer.py`).

| program | smtinv | Spacer | what was found |
|---|---|---|---|
| busycoq PR 158's tail rules (`budgetlp/examples/pr158.py`), with none of the hand-written facts or slopes | **invariant, 5.9 s** | no answer in 60 s | the new inequality `H - 3g - 2z + c(z mod 3, H mod 3) >= 0` (PR 158's slopes), plus `g >= 92`, `z >= 3..5` and `H >= 2002..2004` per class, which budgetlp had to be told. 9 classes, 396 Lean lemmas, 16 s in Lean |
| control `orbit_dom` of 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | invariant, 1.3 s | invariant, 0.1 s | `a` even, `a >= 4`, and a lower bound on `c` per class between 12 and 45 (Lean's hand-written statement has `c >= 6`; the bounds here are the tightest the run allows that are still inductive). 6 classes, 88 lemmas, 3 s |
| control `Good` of 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | invariant, 12.9 s | invariant, 0.7 s | 53 classes by the small values of `a`, `b`, `c`; the class `a = 1, b = 1, c = 0` is not among them (Lean: `b >= 3` unless `a = b = 1` and `c >= 1`). 588 lemmas, 73 s |
| control `Valid` of 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | invariant, 1.9 s | invariant, 0.2 s | `i >= 1`, `j >= 1`, `J` in {0, 1}, with tighter bounds in some of the 7 classes. 149 lemmas, 3 s |
| the nine exact maps of `tools/chc/maps.py` with their halting case as the bad region (1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA, 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB, 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC, 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA, 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---, 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB, 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE, 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC, 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD) | none (each returns a halting state that its best invariant still contains) | no answer | nothing, as `horn-solvers.md` predicts: the halting sets of these maps are thin arithmetic sets. Only the first map finished the whole search (no 2 new inequalities with slopes up to 3, 17 s); the others hit the 60 s limit inside it |

## What this adds to what we had

- **Over budgetlp.** One call, no facts, no pinned slope, and the answer is a full inductive statement instead of
  one inequality relative to assumed facts. Several new inequalities at once (the self test has a program that
  needs both halves of `t = x + y`). Classes by small values, so a disjunctive domain lemma like `Good` is in
  reach. budgetlp keeps what smtinv lacks: exact rational certificates without a solver in the loop, the
  elastic explanation of a failure, ranking functions, and the trace tools.
- **Over Spacer** (`tools/chc`). Spacer is faster on the three small controls and returns no answer on the PR
  158 rules in 60 s, the one input here that is an over-approximate rule system of the kind busycoq proofs use
  (nondeterministic returns, residue credits, slopes up to 3). smtinv's answers also come in a fixed, readable
  shape with a Lean file.
- **No new reach on exact maps.** The limit is the shape of the invariant, the same wall as in `horn-solvers.md`
  and `nonlinear-invariants.md`.

## Where it should be used next

It needs an over-approximate rule system, and writing that system is still the work. Three places have one or
are about to:

1. Any budgetlp rule file: `from_system(S, bad, init)` takes it unchanged. In particular the batch of brainstorm
   item 16 (budgetlp over every partly proved rule table) can call `synthesize` when a single potential fails,
   and gets the missing facts found for it when one exists.
2. New maps going into Lean: the "never stuck" domain lemma (`Good`, `Valid`, `orbit_dom`) can be generated
   with its `omega` proofs instead of written by hand.
3. Recorded events with no rules yet: `synthesize(P, samples=...)` returns the tightest statement of this shape
   that holds on the record and excludes the bad region, which is the lemma to aim for (a candidate only).

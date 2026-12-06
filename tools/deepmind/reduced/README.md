# Reading DeepMind's newer reductions (`tools/deepmind/reduced/`)

Scripts for [`holdouts/DEEPMIND_NEW_REDUCTIONS.md`](../../../holdouts/DEEPMIND_NEW_REDUCTIONS.md). They read the
Lean sources of google-deepmind/cryptids (PRs 60, 61, 68 and 70 to 74; checked at `6718bbb`) and need only Python 3.
`simulate.py` also needs a Lean 4.35 binary, but no Mathlib.

| script | what it does |
|---|---|
| `lean_extract.py` | copies the computable definitions of one proof (inductive types, step functions, start state) and drops everything that mentions tapes, configurations, the machine or propositions; prints a file that plain Lean core compiles after a two-line prelude (`ℕ`, powers of lists) |
| `simulate.py` | for every segmented proof with a `stepMacro`/`stepStack`/`next` and a start, runs the map N macro steps in Lean's interpreter; prints steps done (N = no halt) and the size of the last state |
| `structure.py` | per segmented machine: region kinds of each half-tape, which halves are proved nowhere dense, the forbidden factors used, inductive types and their sizes, literal token words |
| `same_system.py` | screens all four reduction kinds for pairs with the same reduced system: shingle similarity, then equality of the computable definitions up to constructor names, then a line diff of the whole proof files without the machine table |

All results on 6 December 2026 are in `holdouts/dm_new_reductions.json` and the note above. Credit for the
reductions belongs to Google DeepMind; these scripts only read them.

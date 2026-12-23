# budgetlp batch: counter maps read from Lean (brainstorm-50-dec23 item 16)

Runs `budgetlp` over every counter map listed in `specs.py`. The maps are not transcribed: `leanmap.py`
parses the Lean definition (`match`, `if`, `let`, tuples, constructors, Nat arithmetic with truncated
subtraction) and `symexec.py` runs it on symbolic counters, forking at every test, so each path becomes one
guarded affine rule with known residues. `run.py` checks the rules against the map's own orbit, compares the
map with Lean's `#eval` (`--lean`), builds one `System` per residue modulus and calls `synthesize`
(`allow_empty=True`: a potential may say that a residue class is never visited).

    cd tools/py
    python3 -m budgetlp.batch.selftest
    python3 -m budgetlp.batch.run --lean --mods 1,2,3,4,6 --time-limit 45 --resume --out OUT
    python3 -m budgetlp.batch.report OUT/results.json

To add a map, add a line to `specs.py`: machine, the name of the Lean definition, the file it is in and the
start state as a Lean expression. Results of 23 December 2026 (45 maps, no potential):
`holdouts/recent-proofs/followup/budgetlp-batch-dec23.md`.

Not expressible, and reported as such: states that hold a list, products of two counters in a counter of the
next state, `2 ^ k` for a counter `k`, residues of unbounded modulus. Products that only feed a step count
are carried as "not computed" and dropped.

`symexec.extract(module, entry)` returns the rules on their own, for other tools (VASS export, SMT).

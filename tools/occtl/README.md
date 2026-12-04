# One-counter closed tape languages (`occtl`)

Item 12 of `notes/next-30-20261204.md`. Results: `holdouts/recent-proofs/followup/one-counter-ctl.md`.

The abstraction: each side of the head is a window of the `k` nearest cells, kept exactly, plus a summary `(q, c)`
of the rest of that side. `q` is the state of a small deterministic automaton that reads the rest from the far
(blank) end towards the head; `c` is a counter it increases by `a[q][x]` (0 or 1) on each cell. Blank rest is
`(0, 0)`. Pushing a cell into the rest is deterministic; popping one enumerates the preimages, filtered to counter
values the automaton can actually reach.

| file | what it does |
|---|---|
| `occ.c` | breadth-first search of the abstract configurations from the blank tape. Usage: `occ TM k ruleL ruleR T\|X B [maxstates]`. Rules are menu numbers (0 ones, 1 len, 2 zin, 3 blocks, 4 ones2, 5 len2, 6 zin2, 7 none, 8 ends) or `n/DDDD/AAAA` (an `n`-state automaton). Mode `T`: counters saturate above `B`, so the search is finite and `PROVED` means the reachable set is a closed tape language with no halt (sound). Mode `X`: exact counters, dropping configurations above `B`. `HALT_X` means the abstraction is hopeless at any counter bound, because the same path exists with unbounded counters. `OPEN_X` means no halt below the bound |
| `occ2.c` | `occ.c` plus custom automata and, after `HALT_X`, the automaton facts the halting path uses (one `F side q x target add` line each) |
| `occ_chc.py` | relational stage: exact unbounded counters, one Horn predicate per control tuple over `(cL, cR)`, solved by Z3 Spacer. Unused so far, because no abstraction survived `X` mode |
| `cegar.py` | counterexample-guided search over the automata. A SAT solver (CaDiCaL through `python-sat`) proposes both automata and their increments, and `occ2 X` checks the proposal. A halting path blocks the facts it used. `EXHAUSTED` means there is no one-counter language of that shape (n states, window k, counter bound B) |
| `decide.py` | benchmark wrapper: the menu first, then `cegar` for (n, k) = (2, 0..4), (3, 0..3), (4, 1) within a time budget. Prints `result NONHALT` or `result UNKNOWN` |

Needs `pip install z3-solver python-sat`. Build with `gcc -O2 -o occ occ.c && gcc -O2 -o occ2 occ2.c` in this folder.

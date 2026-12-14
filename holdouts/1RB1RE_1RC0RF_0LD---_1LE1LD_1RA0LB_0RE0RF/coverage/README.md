# Coverage attempts for table W (14 December 2026)

Tools written to test whether PR 93's macro rules cover every configuration of table W away from the left end
(brainstorm-50-dec14 item 5). None of them closes; see the README section *Coverage of the macro rules* for what each
run showed. All work in PR 93's frame: W's left side is the short side (blank end), the right side holds the D-list.

| file | what it does |
|---|---|
| `sidedfa.py` | tape-side automata from a regular expression (outward word, then blank), read inward from the blank end |
| `macro.py` | PR 93's 36 rule schemata from `../py/pr93rules.py` as patterns; a macro-level abstract run (rules where they cover, raw W steps with the halt test where not) |
| `auto.py` | inward DFAs: minimise, union, inclusion, pop a pattern, push a pattern, widening by k-round Moore classes |
| `gcheck.py` | exact closure check of a candidate invariant (per mode R/L/J: a left and a right language): coverage by the rules and closure of each rule, with counterexample words |
| `mkg.py`, `collapse.py` | candidate languages from the engine's word shapes (`../engine/shapes.ml`) |
| `sat.py` | saturation of the per-mode languages under the 36 rules from the engine's fast step 7 (`python3 sat.py ROUNDS K`, K = widening depth, 0 = none) |
| `pdsN.py` | post* with one side kept exactly as a stack (blank wall) and the other as window + DFA; a push that kills the DFA is reported as an error (`python3 pdsN.py RX K leftstack`) |
| `pdstrace.py` | the same with a bounded explicit stack, printing the shortest path to a halt or error (to compare with the real run) |
| `concall.py` | calls `CfgR l r` on every right side of up to 4 words from {D0..D4, 10, 1}, run concretely: exit state and cell |
| `left_grammar_BC.txt`, `right_grammar_BC.txt` | the expressions built from the shapes of starts B and C (3,000,000 fast steps each) |

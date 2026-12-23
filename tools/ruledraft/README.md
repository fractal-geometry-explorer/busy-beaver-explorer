# ruledraft: draft rule tables read off a run, and Lean proofs of the rules that hold

Built for the batch decode pass of 21 December 2026 (item 20 of `notes/brainstorm-30-dec21.md`): every holdout ranked
"Not decoded yet" gets a draft rule table, or numbers that say why it has none. Results:
[`holdouts/DECODE_PASS.md`](../../holdouts/DECODE_PASS.md), one `DRAFT_RULES.md` per machine folder.

| file | what it does |
|---|---|
| `evsnap.c` | runs a machine from blank tape and prints the whole tape each time the head stands on an end cell of the visited tape (a *visit*; the head must have gone at least 4 cells away from that end since the last one), as cells or, with `WORDS=w1,w2,...`, as tokens `a^12 0110 b^3` |
| `ruledraft.py` | the direct view: picks a vocabulary of periodic words (period up to 12, at least three copies, the spelling that covers most), reads every visit's tape as tokens, compares consecutive visits to the same end (common prefix and suffix of words, moved exponents, rewritten middle) and groups the changes into *kinds*; for each kind it looks for exact laws of the new exponents (old + c, a·old + c, a·u + b·v + c, or affine by residue mod 2..8). Then the same one level up, between *phase starts* (a change of a kind not seen in the last four). Also measures where changes happen (how many words a visit changes, how often it reaches the far half of the tape) |
| `deepview.py` | the same comparison on the accelerated run of `tools/py/bbtools/rleaccel_rec.py` (block size and back symbol from its probe): one token per run of a K-cell block, visits taken when the head faces the blank end. Reaches the phases of counters whose phases double or grow by 3/2, far beyond direct simulation |
| `autoprove.py` | Lean proofs of visit rules: takes an observed pair of consecutive visits, keeps the tokens from the visited end as deep as the run needs (the rest of the tape is an unknown context, or blank once the window is the whole tape), turns each word exponent into `md·v + c` (md = 1, 2, 3, 4, 6, c small), and asks `bbtools.symtm.prove` for the run from one to the other (single steps, shift rules, re-bracketing). A rule that proves is kept if it applies to at least 3 observed visits; it is then a theorem for every value of its variables and every far tape. `--write --check` puts them in the machine's `lean/VisitRules.lean` and compiles it |
| `batch.py`, `provebatch.py` | the three programs over a list of machines, four (or `-j`) at a time, one JSON per machine |
| `leanretry.py` | recompiles a machine's `VisitRules.lean` and drops the rules on which Lean times out, recording them under `lean_dropped` |
| `report.py` | writes each machine's `DRAFT_RULES.md`, `holdouts/DECODE_PASS.md` and `holdouts/decode_pass.json` from the batch results |
| `cover.py` | the coverage pass (23 December 2026, [`holdouts/COVERAGE_PASS.md`](../../holdouts/COVERAGE_PASS.md)): keeps autoprove's rules and goes on through every pair of consecutive visits of the first 10^9 steps that no rule covers. It adds *open* rules, whose end is what the symbolic run reaches after the observed number of steps (so a phase change such as `(011)^n` to `1^(3n+2)` is a rule), searches block by block how each block has to be written for the run to go through, and proves the legs between the two ends so that a far-end visit spanning a whole phase is a chain of proved rules. `--write --check` rewrites the machine's `VisitRules.lean` |
| `itersym.py` | inner loops for `cover.py`: the symbolic run notices that its configuration has come back to the same shape with exponents shifted by constants (one block shrinks, another grows), proves one round for all exponents (`…_cyc<i>`), `k` rounds by induction on `k` (`…_iter<i>`, step count `…_time<i>` by recursion) and jumps as many rounds as the shrinking block allows. Shapes are compared in a normal form (primitive words in their least rotation, literal stretches folded, neighbouring repeats merged); each re-bracketing is a Lean step of its own. Rules found this way are the *iterated* rules |
| `coverreport.py` | writes each machine's `COVERAGE.md`, `holdouts/COVERAGE_PASS.md` and `holdouts/coverage_pass.json` from the results of `cover.py` |

```sh
python3 tools/ruledraft/ruledraft.py MACHINE                    # draft table from 10^9 direct steps
python3 tools/ruledraft/deepview.py MACHINE --budget 60         # the same on the accelerated run
python3 tools/ruledraft/autoprove.py MACHINE --write --check    # prove the visit rules that hold (needs Lean)
python3 tools/ruledraft/cover.py MACHINE --json out.json --write --check   # every visit of 10^9 steps (minutes)
python3 tools/ruledraft/cover.py MACHINE --json out.json --max-file 3000000 --write --check   # a larger rule file (default 1 MB)
python3 tools/ruledraft/cover.py MACHINE --no-iterate ...   # without inner loops (the first version of the pass)
```

**What the verdicts mean.** `drafted`: at most 12 kinds and 95% of visits in kinds seen at least three times.
`mostly`: the 10 commonest kinds cover 80% and few new kinds appear late. `no-words`: more than 30% of the tape is
not in repeated words of up to 12 cells. `open-ended`: more than a third of the kinds first appear in the second half
of the window. `scattered`: none of these. All of it is read off one bounded run; only the theorems of
`VisitRules.lean` are proofs, and a visit rule says nothing about how often it applies later.

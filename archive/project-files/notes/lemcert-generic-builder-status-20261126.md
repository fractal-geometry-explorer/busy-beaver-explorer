# Generic lemma-certificate builder: status on 26 Nov 2026

The goal was a generic version of the PR #37 method (DeepMind's cryptids proof for
1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---). The plan was to apply it to the F04 machines (48) and
the R15 machines (95).

**Result: the builder does not yet reproduce PR #37 on its own machine, so no F04 or R15 machine
has been closed.** Nothing has been pushed. The code is in
`/mnt/project-files/lemcert-wip/lemcert-20261126.tgz`; unpack it into `tools/py/lemcert/`.
The main files are engine.py, search.py, search2.py and verify.py. Test drivers are dbg10.py
(the command-line options are listed in the file) and dbg15/17/18/19.py.

## What the tool does
- A symbolic simulator over run-length tapes. Each item is (word, count), where a count is a
  linear form over naturals. The simulator has shift rules and proved loop rules (induction from
  a generic pattern with adaptive minimum counts), plus a "look-ahead" that finds loops whose
  iterations are cut by lemma calls.
- Lemma nodes (procedure summaries):
  - A context keeps a few cells or runs on each side, and S marks "the caller's tape".
  - A node records exits (state, direction, the other side). The exits are found by a fixpoint
    over the dependency graph, with incremental re-exploration of call sites.
- Abstract counts `c + p·v` (a lower bound with a residue mod p), the analogue of capD. Run-mode
  context cuts. Two-sided "frame" lemmas (untouched tape survives a call). Splitting a long
  counter run at a call, as in DeepMind's E(6) context. "Tail loops", which close walks into the
  unknown tail by generalising an ancestor.
- verify.py: a sampling checker that runs concrete instances of every lemma and checks that each
  observed exit is covered. It found no unsound lemma in the last version.

## Why it does not close yet
1. **Bound decay.** The proof needs the counter to stay ≥ 42 through a whole round
   (k' = 2⌊2(k−10+c)/3⌋). The proof only works if the counter's exact linear value survives
   until the round ends. Every place where a top-level configuration becomes a new lemma
   re-abstracts the counter, and the bound drops (44 → 26 → 15 → …) until a spurious halt
   appears. I closed several of these leaks: following whole rounds exactly, keeping the start
   lemma without a residue, and splitting the counter at calls. Others remain.
2. **The tail fact is lost.** DeepMind's key exit fact is "a run of 2s, then a digit ≥ 5". In
   cell terms that is `(001)^c 0^{≥5} 1`. My exits generalise the zero-run to a lower bound
   taken from the constant part of a symbolic count, which is often 2. The fact is then lost, and
   the search follows "era" branches (×4 growth of a (01)^N run) that never return to E k.
3. **Search size.** Without the two facts above, the search grows to thousands of lemmas and
   hits the 20,000-step-per-lemma cap or memory (up to 14 GB). DeepMind needed 578 lemmas.

## What would be needed
- A run-length domain that is digit-level rather than cell-level. Run lengths would be capped as
  "exact below 9, else 6 + d mod 3", and the right tape abstracted to one digit or one run of
  equal digits followed by a coarse atom (DeepMind's RT: nil / ≥5 / ≥3 / any). Exits would be
  bucketed in that domain.
- Exact tracking of the main counter between round points. Only the round point itself should be
  a lemma, with k ≥ K as its single numeric fact.
- Each of these is close to writing DeepMind's encoding by hand. A truly generic version would
  have to discover the digit encoding (which runs are digits, which side is the stack) per
  machine.

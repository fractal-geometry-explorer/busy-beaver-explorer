# busy-beaver-explorer

Explorations of six-state Busy Beaver machines.

**Where things stand:** of bbchallenge's <!-- n:total -->608<!-- /n --> BB(6) holdouts, <!-- n:decided -->154<!-- /n --> are decided (<!-- n:halts -->54<!-- /n --> halt, <!-- n:nonhalting -->100<!-- /n --> never halt) and <!-- n:undecided -->454<!-- /n --> are undecided, <!-- n:undecided_on_list -->445<!-- /n --> of them still on bbchallenge's newer list of <!-- n:list -->465<!-- /n -->. Who decided which machine, when and how is on the
[progress page](https://fractal-geometry-explorer.github.io/busy-beaver-explorer/holdouts/progress.html). Every count in this form is written by `holdouts/progress.py` from the machines' `status.json` files, and the tests fail when one is stale.

## Contents

- [`bb6-holdout/`](bb6-holdout/): research on the holdout `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`, one of the
  six-state machines whose halting status is open. It contains Lean 4 proofs of the mark rules, the round theorem and
  two loop theorems, certificates with independent checkers, an exhaustive check showing that no clean tape below
  2^65 reaches a halt, the research log and the programs behind it. The question is not settled there.
  - [`bb6-holdout/README.md`](bb6-holdout/README.md): what is established and how to check it
  - [`bb6-holdout/HANDOFF.md`](bb6-holdout/HANDOFF.md): state of the work and proposed next steps
  - [`bb6-holdout/notes/LAB_NOTES.md`](bb6-holdout/notes/LAB_NOTES.md): the full research log
  - [`bb6-holdout/ngramcps/README.md`](bb6-holdout/ngramcps/README.md): why the deciders that settled BB(5) fail on it
    (n-gram CPS run at every practical width, and a proof that it fails at every width up to 1,000)
- [`bb6-1RB1RA_1RC1LB/`](bb6-1RB1RA_1RC1LB/): work on the open machine `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`,
  just started: bounded runs and shift rules in Lean, observations of its run
  ([`README.md`](bb6-1RB1RA_1RC1LB/README.md), [`notes/LAB_NOTES.md`](bb6-1RB1RA_1RC1LB/notes/LAB_NOTES.md)).
- [`bb6-1RB1RA_1LC1LD/`](bb6-1RB1RA_1LC1LD/): work on the open machine `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`,
  just started: the machine in Lean on the shared library, bounded runs, first observations
  ([`README.md`](bb6-1RB1RA_1LC1LD/README.md), [`notes/LAB_NOTES.md`](bb6-1RB1RA_1LC1LD/notes/LAB_NOTES.md)).
- [`bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/`](bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/): work on the open machine
  `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` (not the `1RB1RA_1RC1LB` machine above; they share three states), just
  started: the run as passes, a tested closed form of the pass map on block lengths, the pieces of a pass in Lean
  ([`README.md`](bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/README.md),
  [`notes/LAB_NOTES.md`](bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/notes/LAB_NOTES.md)).
- [`bb6-1RB0LF_1RC0LB/`](bb6-1RB0LF_1RC0LB/): work on the open machine `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`,
  just started: the machine in Lean on the shared library, bounded runs, first observations, a generated explainer
  ([`README.md`](bb6-1RB0LF_1RC0LB/README.md), [`notes/LAB_NOTES.md`](bb6-1RB0LF_1RC0LB/notes/LAB_NOTES.md)).
- [`bb6-1RB1RF_1LC0LB/`](bb6-1RB1RF_1LC0LB/): work on the open machine `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`,
  just started: the halting shape (every halt comes from `E>0 1 1`) and the sweep rules in Lean, bounded runs, and
  first observations of its macro structure, walls in front of which the run from blank tape replays
  ([`README.md`](bb6-1RB1RF_1LC0LB/README.md), [`notes/LAB_NOTES.md`](bb6-1RB1RF_1LC0LB/notes/LAB_NOTES.md)).
- [`bb6-vampire-family/`](bb6-vampire-family/): seven holdouts that are one core table with F0 varied (the family
  studied in Thomas Reus's vampire-family repository): proved in Lean that each machine halts iff an explicit map on
  (context, n) reaches a halting entry, and 2^18 passes of that map without a halt
  ([`README.md`](bb6-vampire-family/README.md)).
- [`collatz-lhard/`](collatz-lhard/README.md): exploring a Lean formalization of the draft "Collatz prediction is
  L-hard": the affine shift law, every finite computation of the draft for all parameter values, the Appendix B
  twelve-slot machine running every word, the ORD walk up to five vertices; in Mathlib, Lemma 1's Fourier claim from
  the coalescence estimate, path tracking and the deterministic steps of Appendix A; and a plan for the rest.
- [`holdouts/ONE_LEMMA_AWAY.md`](holdouts/ONE_LEMMA_AWAY.md): the "one lemma away" board (6 December 2026): every open
  holdout whose halting question is reduced to one stated condition, the condition in one sentence, where the
  reduction is proved, and a shortlist of the cheapest wins (`holdouts/one_lemma_board.py` from
  `holdouts/one_lemma_away.json`).
- [`holdouts/TECHNIQUES.md`](holdouts/TECHNIQUES.md): techniques that carry over between holdouts (9 December 2026):
  engines and speedups, ways of stating rules, Lean proof patterns, invariant searches, dead ends, and follow-ups.
- [`holdouts/FAMILIES.md`](holdouts/FAMILIES.md): the undecided holdouts (<!-- n:undecided -->454<!-- /n --> today) regrouped into
  families that one proof technique could settle together, ranked, with the technique recommended for each.
- [Ranking](https://fractal-geometry-explorer.github.io/busy-beaver-explorer/holdouts/ranking.html): every undecided
  holdout ranked by how close it is to a decision, with the next concrete step for each and the top ten recommended
  attacks (`holdouts/rank.py`; the page, `RANKING.md` and `ranking.json` are built on main by the Pages workflow and
  not committed, like the holdout map, families and recent results: see
  [`holdouts/README.md`](holdouts/README.md#shared-pages-are-built-on-main-not-committed)).
- [Equivalence map](https://fractal-geometry-explorer.github.io/busy-beaver-explorer/holdouts/equivalence-map.html): the
  holdouts proved to halt together (with or without an open condition), the ties that failed, and the count of distinct
  open questions left (`holdouts/equiv_map.py` from `holdouts/equivalences.json`; built on main, not committed).
- [`tools/collatz/TRIAGE.md`](tools/collatz/TRIAGE.md): the 98 Collatz-like holdouts (family R15) sorted by their next
  step (halt hunt, outside proof, prove the map, decode, number theory), with long halt-hunt runs; interactive version
  with an in-browser map runner: [`pages/holdouts/collatz-family.html`](pages/holdouts/collatz-family.html).
- [`collatz-fewslot/`](collatz-fewslot/README.md): preparation for a search for shorter fixed-width constants in the
  Collatz L-hardness draft (5-slot Barrington machines, the 12-slot Appendix B blocks): exact checker, fast scanner,
  a compiler from branching programs to Collatz seeds with F(x) checked directly, pilot results and a search plan
  ([`PLAN.md`](collatz-fewslot/PLAN.md)).
- [`collatz-numerics/`](collatz-numerics/README.md): numerical checks of the Collatz L-hardness draft: Monte Carlo
  of the coalescence rate (Appendix A), exact FFT checks of Lemma 1's Fourier step, and a test of the explainer page's
  12-slot machine.
- [`random-machines/`](random-machines/README.md): a separate question, about random machines rather than six-state
  ones: what share of N-state, 2-symbol machines have halting independent of ZFC as N → ∞. The simulators (C), the
  runs up to N = 10^8, the results tables and the status of the bounds (a proved floor of about N^−156, a routine
  ceiling of 79.7%, and the unproved "stuck lemma" that would lower it). Explainer:
  [random-machines page](https://fractal-geometry-explorer.github.io/busy-beaver-explorer/random-machines/).
- [`crosscheck/`](crosscheck/README.md): an independent cross-check of the 85 decided holdouts (22 November 2026): an
  explicit table check of every name against busycoq's parser, every Rocq proof restated on busycoq's own definitions
  and rebuilt, a scan of all Coq and Lean files, and a new simulator. No discrepancy.
- [`holdouts/recent-proofs/`](holdouts/recent-proofs/): the methods of the 32 proofs of 17 to 19 November 2026 and four attempts to reuse them.
- [`holdouts/`](holdouts/): every other machine of bbchallenge's list of 608 BB(6) holdouts (30 October 2026), one
  folder each: a first bounded run (10^9 steps) sorted by the growth shape of each side of the tape, the machine in
  Lean with its halting configurations and bounded runs from blank tape, and an explainer page; the map of all 608 is
  [`pages/holdouts/index.html`](pages/holdouts/index.html) ([`holdouts/README.md`](holdouts/README.md)). bbchallenge's newest list of 465
  (26 December 2026) drops 143 of them; the map marks those, with the verdict upstream.
- [`tools/`](tools/): machine-agnostic tooling taken from the holdout's code: a Lean library for any machine (with
  proved bounded-run evaluation), a symbolic prover that writes Lean proofs of shift rules, C and Python simulators,
  a parallel parts runner with a checked merge, an invariant finder, a word view of the tape, and builders for a
  proof-status page, an interactive explainer and an explainer's status panel
  ([`tools/README.md`](tools/README.md)).
- [`pages/`](pages/): the explanatory pages (open them in a browser): the holdout's proof status
  ([`proof-status.html`](pages/proof-status.html)), summary page
  ([`closing-gap-rule-map.html`](pages/closing-gap-rule-map.html)) and mark-rule stepper, and two pages on the BB(6)
  champion found by mxdys in 2025.

## Checking the Lean proofs

The proofs need Lean 4.34.0 (core library only, no Lake). [`scripts/setup-lean.sh`](scripts/setup-lean.sh) installs
it to `/opt/lean-4.34.0` and sets `LEAN` and `LEANLIB` in `/etc/profile.d/lean.sh`. Then:

```sh
. /etc/profile.d/lean.sh
cd bb6-holdout/lean && ./check.sh      # all 21 files, under a minute
```

The shared library and the other machines: `tools/lean/check.sh`, `bb6-1RB1RA_1RC1LB/lean/check.sh`,
`bb6-1RB1RA_1LC1LD/lean/check.sh`, `bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/lean/check.sh`,
`bb6-1RB0LF_1RC0LB/lean/check.sh`, `bb6-1RB1RF_1LC0LB/lean/check.sh` and
`bb6-vampire-family/lean/check.sh`;
`python3 tools/tests/test_tools.py` tests every tool (CI runs it on each pull request, `.github/workflows/tests.yml`).

The two loop theorems in `bb6-holdout/lean/thm/` take 13 and 40 minutes; see `bb6-holdout/README.md`.

`tools/lean/check.sh` does not compile a module again when its source and everything it imports are unchanged:
it reuses the earlier `.olean` in `out/`, or one from a shared build cache directory named by `LEAN_CACHE`
(keyed by a hash of the lean version, the source and its imports; see the comment at the top of the script).
`LEAN_CACHE=off` compiles and checks every file again.

# Random Turing machines: how many are independent of ZFC?

The question: among all N-state, 2-symbol Turing machines started on a blank tape, what share have a halting
question that ZFC can neither prove nor refute, as N → ∞? This folder holds the code, data and results of a December
2026 investigation of that question. The explainer page is
[`../pages/random-machines/index.html`](../pages/random-machines/index.html) (published on the GitHub Pages site).

[`HANDOFF.md`](HANDOFF.md) is the most detailed status note: what is proved, what is open, the large-N numbers and how
to continue the runs.
[`STEP_B.md`](STEP_B.md) is a later note (23 December) on one open step, the length of copied runs: an exact measurement
up to N = 10⁷ and a partial proof.

## Where the bounds stand

Only non-halting machines can be independent, because a halting run is itself a proof that the machine halts. So a cap
on the independent share needs a floor on machines that are *provably settled*. A ceiling on halting does not give
one.

| statement | status |
|---|---|
| independent share ≥ c·N^−(k+1), where k is the size of the smallest known ZFC-independent machine. k = 155 on the bbchallenge wiki as of December 2026, so the bound is about N^−156 (the original write-up used Riebel's 745). | proved (copy the machine onto k of the N states) |
| independent share ≤ 79.7% + o(1) in the Busy Beaver count and with exactly one halting transition; ≤ 32.9% + o(1) when each transition halts with probability 1/(4N+1) | proved, with error O(√(log N / N)): [`proofs/CEILING.md`](proofs/CEILING.md) (reachability in a random 2-out digraph, θ = 1 − e^−2θ ≈ 0.797; checked by `src/ceiling_check.py`) |
| P(halt) = E\|U\|/2N with one halting transition, where U is the set of transitions a halt-free machine ever uses | proved (coupling) |
| P(halt) ≳ 1.25/√N, P(cycler) ≳ 0.08/√N, P(translated cycler) ≳ N^−3/4 | proved (birthday estimates) |
| "stuck lemma": after a fresh transition, the chance of never using another is ≤ K/N | **conjecture**, supported by direct trap counts; would give halting ≥ a constant and independent ≤ about 57.5% |
| almost every sampled machine is settled once the step budget is large enough | empirical (up to N = 10⁸) |

## The three random models

- **Busy Beaver count** (the standard one): each transition is one of 4N + 4 options (write 0/1, move L/R, go to one of
  N states or to the halt state H), so it halts with probability 1/(N + 1).
- **Exactly one halting transition:** one of the 2N transitions, chosen uniformly, halts.
- **Independent halts:** each transition is one of 4N + 1 options, one of them HALT, so it halts with probability
  1/(4N + 1). This is what `tm.c` and `sim.py` sample.

Every result names its model.

## Contents

- `src/`: every program. Build any of them with `gcc -O3 -march=native -o X X.c -lm`. All 70 C files compile with gcc.
  - `tm.c`: the first full simulator (independent halts). Exact deciders for halting, cyclers (Brent's method,
    verified cell by cell) and translated cyclers (record-to-record tape comparison). Usage:
    `tm N samples budget_multiplier seed`; the budget is max(20,000, multiplier × N) steps. Prints
    `N samples budget halt cycler translated undecided median_step p99_step decided_within_10N`.
  - `tm1.c`: the same with exactly one halting transition. `tm_verify.c` and `tm1_verify.c` are the verification
    runs: they keep simulating machines after a loop verdict to check that none ever halts.
  - `tm0big.c`, `tm0stop.c`, `tm1big.c`, `tm0u.c`, `tm1u.c`, `tmearly.c`, `tmlate.c`, `tmgap.c`, `tmone.c`: halt-free
    runs for large N that record the share of the table used (the input to the coupling identity). `tm0big N samples
    budget_mult seed`, with the environment variable `TAPEHALF` for the tape size.
  - `reach.c`, `reach2.c`: how often every halting transition is unreachable from the start state, and how the
    reachable share concentrates at θ.
  - `trap*.c`, `coin*.c`, `lazy*.c`, `assump.c`: direct tests of the stuck lemma (trap states at checkpoints).
  - `cycles.c`: short directed cycles in random 2-out digraphs (expected count 2^k/k).
  - `minimal.c`: the history-free model of the escape-time blow-up (it does not blow up).
  - `clone*.c`, `runs*.c`, `drift.c`, `inward*.c`, `dwell.c`, `path*.c`, `mfac.c`, `mind*.c`, `srw*.c`, `edge*.c`,
    `adv*.c`: the random-walk lemma for the head's path (edge terms, copied runs, elephant-walk drift).
  - `exactm.c`, `coins.c`, `ideal_run_law.py`, `exact_summary.py`, `exact_tables.py`, `coins_summary.py`: the exact
    conditional law of the copied-run length and its coin-matching anatomy ([`STEP_B.md`](STEP_B.md)).
  - `sim.py`: the first quick Python prototype (fixed 20,000-step budget; superseded by `tm.c`).
  - `run1e7.sh`: the batch driver used for the 10⁷ runs (paths inside it are from the original machine).
- `proofs/`: written-out arguments.
  - [`CEILING.md`](proofs/CEILING.md): the full proof of the 79.7% (and 32.9%) ceiling. `src/ceiling_check.py`
    recomputes its numbers exactly and by direct simulation (`results/ceiling_exact.csv`).
  - [`SPLICED.md`](proofs/SPLICED.md): the path lemma for spliced itineraries. The counting part is proved; the lemma
    itself is stated as a conjecture with the two facts it still needs. `src/lazy3.c` measures the trap weight by
    number of splices (`results/spliced_by_count.csv`).
- `data/`: raw outputs of the halt-free runs. In `h_N.txt` each line is `M class used visited steps`, with class
  1 = cycler, 2 = translated cycler, 3 = undecided (budget or tape), 4 = stopped at XSTOP. `s035_*` are runs stopped at
  x = 0.35; `coin*` are trap-count experiments.
- `results/`: every table and figure from the investigation, including
  - `random_tm_results.csv` (independent halts) and `random_tm_one_halt_results.csv` (one halting transition): fates
    of 10,000 machines per N, budget 100 × N, with budget-sensitivity reruns at the bottom;
  - `halting_share_from_coupling.csv`: halting share in all three models from the coupling identity, N = 10² to 10⁸;
  - `table_use_tail_by_N.csv`, `reachable_concentration.csv`, `trap_hazard_*.csv`, `limit_estimate_from_late_hazard.csv`;
  - `exact_*.csv` and `coin_matching_by_cell_class.csv`: the tables of [`STEP_B.md`](STEP_B.md);
  - `notebook.ipynb` and `log.md`: the recorded analysis cells.

  The raw outputs of earlier experiments (`raw_other.zip`, 17 MB) are not committed; they are in the project's files.

## References

- A. Yedidia and S. Aaronson, *A relatively small Turing machine whose behavior is independent of set theory*,
  Complex Systems 25(4), 2016. [arXiv:1605.04343](https://arxiv.org/abs/1605.04343)
- bbchallenge wiki, [*Logical independence*](https://wiki.bbchallenge.org/wiki/Logical_independence): the history of
  the smallest ZF-independent machines (745 states, J. Riebel, 2023; 155 states, December 2026). The wiki treats the
  ZF and ZFC values as equal.
- J. D. Hamkins and A. Miasnikov, *The halting problem is decidable on a set of asymptotic probability one*, Notre Dame
  Journal of Formal Logic 47(4), 2006. [doi:10.1305/ndjfl/1168352664](https://doi.org/10.1305/ndjfl/1168352664)
- R. M. Karp, *The transitive closure of a random digraph*, Random Structures & Algorithms 1(1), 1990.
  [doi:10.1002/rsa.3240010106](https://doi.org/10.1002/rsa.3240010106)

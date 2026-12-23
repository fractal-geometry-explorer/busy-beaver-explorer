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

## Small N, exactly (N = 2 to 5)

For 2 to 5 states nothing needs sampling: every machine's fate is known, because the longest halting times
S(2..5) = 6, 21, 107, 47,176,870 are proved. [`smalln/`](smalln/) enumerates **all** (4N + 4)^2N machines of the Busy
Beaver count (20,736; 16,777,216; 25.6 billion; 63.4 trillion) as a weighted tree and gives the exact share of each
fate in all three models. Results: [`results/small_n_exact.csv`](results/small_n_exact.csv) (with the halting share
as an exact fraction) and `smalln/out2.txt` to `out5.txt` (multiplicities by fate and number of transitions used).

One halting transition:

| N | halts | cycler | translated cycler | other non-halting | sampled halting share (10,000 machines) |
|---|---|---|---|---|---|
| 2 | 42.480% | 2.051% | 55.469% | 0 | 42.21% |
| 3 | 38.275% | 3.556% | 58.108% | 0.0616% | 38.38% |
| 4 | 35.446% | 4.578% | 59.871% | 0.1046% | |
| 5 | 33.361% | 5.316% | 61.187% | 0.1369% | 33.18% |

Busy Beaver count:

| N | machines | halting machines | halts | cycler | translated cycler | other non-halting |
|---|---|---|---|---|---|---|
| 2 | 20,736 | 9,784 | 47.184% | 2.074% | 50.685% | 0.0579% |
| 3 | 16,777,216 | 7,571,840 | 45.132% | 3.177% | 51.602% | 0.0895% |
| 4 | 25,600,000,000 | 11,140,566,368 | 43.518% | 3.934% | 52.436% | 0.1126% |
| 5 | 63,403,380,965,376 | 26,751,695,615,616 | 42.193% | 4.490% | 53.187% | 0.1304% |

Independent halts: 17.756%, 16.367%, 15.380%, 14.625% halt (sampled: 17.63%, 16.21%, n/a, 14.24%).

What this says about the large-N picture:

- **The samples are right at small N.** Every sampled value above is within 1.1 standard errors of the exact one.
- **Small N is on the falling branch.** The halting share falls with N in all three models, joining the sampled dip
  (15.6% at N = 300 with one halting transition) before the rise that the large-N runs follow. With one halting
  transition, the 33.4% of N = 5 is not reached again until N is between 10⁶ and 10⁷.
- **The coupling identity holds exactly.** `compare.py` checks, as equalities of fractions, that the halting share
  equals E|U|/2N with one halting transition and 1 − E[(1 − p)^|U|] in the other two models, where U comes from the
  halt-free leaves alone. The mean share of the table used is x = 0.425, 0.383, 0.354, 0.334 for N = 2 to 5.
- **Everything is settled, and almost all of it by the two loop tests.** The "other non-halting" machines (bouncers,
  counters and the rest of the BB(5) zoo) are 0.06% to 0.14% of all machines, growing with N. That matches the
  0.06% and 0.14% "undecided" in the sampled runs at N = 3 and 5 (one halting transition), which are therefore real
  non-loops, not budget artifacts. For N = 5 the "other" column is an upper bound and the two loop columns are lower bounds: loops were
  looked for during the first 2,000 steps of each run (200,000 for the 489,913 hardest leaves). At N = 4 the
  budget was 20,000 steps, and raising it from 1,000 to 20,000 moved 278 of 4.0 million leaves.
- **Reachability explains under a third of the non-halting share.** `reach_small.c` gives the exact chance that the
  halting transition cannot be reached in the state graph: 12.5%, 17.3%, 19.6%, 20.9% for N = 2 to 5 with one
  halting transition (limit 1 − θ = 20.3%), and 25.9%, 26.2%, 26.1%, 25.9% for the Busy Beaver count. At N = 5,
  66.6% of machines with one halting transition never halt; 20.9 points of that are unreachable halting
  transitions and 45.7 points are machines that could reach it in the graph but never do.
- **Halting is fast.** At N = 5, 98.0% of halting machines halt within 7 steps and 99.92% within 15; machines that
  take more than 1,023 steps are 3.5 × 10⁻⁹ of the halting ones.
- **A caution on the birthday floor.** Read as a bound for every N, "P(halt) ≳ 1.25/√N" fails at small N: it gives
  0.56 at N = 5 against the exact 0.334 (and 0.23 at N = 30 against the sampled 0.21). It is an asymptotic
  statement; 0.625/√N (a state repeats after about 1.25√N steps, each using one of 2N transitions) is below the
  exact values for N = 2 to 5.

How it is computed and checked:

- `smalln/smalln.c` grows the transition table only when the run needs a new transition. The children of a node are
  HALT or one of 4 × (states used so far + one new state) transitions. Symmetry is counted, not dropped: the mirror
  image of the first move doubles the multiplicity and "one new state" carries a factor (N − used). A leaf with k
  non-halting transitions and multiplicity m then has probability m·(4N + 4)^−k (times 4/(4N + 4) if it halts) in the
  Busy Beaver count, m·(4N + 1)^−(k + 1 or 0) with independent halts, and the halt-free leaves give the model with one
  halting transition. `shares.py` checks that the probabilities sum to exactly 1 and the machine counts to (4N + 4)^2N.
- A run is non-halting once it has made S(N) steps without meeting an undefined transition. For N = 5 that would be
  too slow for 60 million leaves, so two standard closed-set arguments are tried first (backward reasoning, 40
  steps; n-gram closed sets, radius 2 to 10); 489,913 leaves needed the full 47,176,870 steps, run with an 8-cell
  block stepper. N = 5 has 968 million leaves and took 6.5 core-hours (`run5.py`, 400 slices).
- Checks: `brute.c` simulates every table for N = 2 and 3 one by one, with no tree and no symmetry, and gets the same
  halting and cycler counts (9,784 and 430; 7,571,840 and 533,060). The longest halting times found are 6, 21, 107
  and 47,176,870, the last on `1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA`, the known champions. For N = 4, running with the
  closed-set arguments and the block stepper switched on (and a false step bound of 3,000,000 so that they matter)
  gives the same halting counts as the plain run that uses only S(4) = 107.
- Reproduce: `gcc -O3 -march=native -o smalln smalln.c; ./smalln 4 -c 20000 -o out4.txt` (a minute);
  `python3 run5.py 0 1` for N = 5 (it writes `task_*.txt`; `compare.py` accepts the directory);
  `python3 compare.py out2.txt out3.txt out4.txt out5.txt`.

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
- `smalln/`: the exact enumeration for N = 2 to 5 (section above).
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

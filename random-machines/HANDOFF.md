# Random Turing machines: handoff for a new project

Status as of 20 December 2026. This note plus the files in this bundle are enough to pick the work up in a new chat.

**Main write-up (living doc):** https://claude.ai/artifact/TttFcVJ57cF5GrTjZCaWcj
("Random Turing machines: toward a provable floor on halting"). It holds the full argument, all tables and the open-steps table. Read it first.

## The question

What share of N-state, 2-symbol Turing machines (blank tape) have halting undecidable in ZFC, as N → ∞? Only non-halting machines can be independent, so the work bounds the halting share from below and the provably non-halting share from above.

Three random models are used throughout:
- **Busy Beaver count:** each transition halts with probability 1/(N+1).
- **One halting transition:** exactly one of the 2N transitions halts.
- **Independent halts:** each transition halts with probability 1/(4N+1).

## What is proved

- **Reachability ceiling.** θ ≈ 0.797 solves θ = 1 − e^(−2θ). Provably non-halting share ≥ 20.3% (Busy Beaver count and one halting transition) and 67.1% (independent halts), so undecidable ≤ 79.7% (32.9% for independent halts). The reachable share concentrates at θ with spread 0.52/√N (measured, N = 10³–10⁶). Written out in full in `proofs/CEILING.md` (23 December), with error term O(√(log N / N)).
- **Coupling identity.** P(halt) = E|U|/2N with one halting transition; 1 − E[(1−p)^|U|] otherwise. U is the set of transitions a halt-free machine ever uses, and x = |U|/2N.
- **Birthday lower bounds:** halt ≳ 1.25/√N; cycler ≳ 0.08/√N; translated cycler ≳ N^(−3/4).
- **Lazy-revelation reduction:** E|T| ≤ E[S′(L)].
- **Random-walk lemma, simple random walk.** Window sum ≤ about 24 for every t:
  - bulk part exactly 2;
  - edge term B ≤ 8.24, by the dwell identity;
  - edge term A ≤ 4·2.561·√(5/3) ≈ 13.22, plus O(1/√t). This uses Cauchy–Schwarz on a past/future split, the reflection principle with P(S_n = j) ≤ √(2/(πn)), and Σ 1/√(s(t−s)) ≤ π.
- **Worst-case confinement lemma (outline).** Works for q < 0.2 (x < 0.11); term B carries over for x < 0.029.
- **Averaging over checkpoints.** The union bound sums trap counts over checkpoints, so only Σₜ term A(t) is needed. That reduces a constant floor to two facts, (A) and (B) below, and removes the O(log t) loss.
- **Uniform next state after a fresh step.** A first-used transition's next state is uniform and independent, so after a fresh step P(next step copied) ≤ 2x.

## What is open (for the constant floor on machine paths)

1. **(A) Staying above the start.** Need E[2^(−v) | past] ≤ C/√n for every exploring past. Exit-time argument at block level; variance is rigorous. Needs the total conditional drift to be O(√n).
   - Machine paths are measured to be elephant random walks: drift ≈ α·Xₛ/s, with α ≈ 3–5·x (correlation 0.82–0.91).
   - *Open:* show the stopping rule (runs end on a mismatch) doesn't bias which history stretches are replayed. The measured bias halves the drift, which is the safe direction.
2. **(B) Cumulative near-maximum count, O(√T).** Charging argument plus Doob's inequality; "new maximum within 2 steps with p ≈ 1/4" is rigorous after fresh steps.
   - *Open:* bounded conditional mean copied-run length, uniformly over pasts. Measured worst past 7.75 (N = 10⁵) and 5.45 (N = 10⁶). The second moment is NOT bounded.
   - *Update, 23 December:* [`STEP_B.md`](STEP_B.md) computes this conditional mean exactly, up to N = 10⁷. Away from the tape edge it is the same for every past up to N^−1/2 (4.25 at x = 0.02; exactly 4 in the limit of an empty table), and the k⁻² tail and unbounded second moment come from a few trap-like start states per past. At edge pasts, with runs cut at a fifth of the history, the mean is about 14. Not proved; reduced to the window-sum lemma plus an edge term.
3. Also not written up: non-coin cells. The path lemma for spliced itineraries turned out not to be routine: `proofs/SPLICED.md` (23 December) proves the counting part, states the lemma as a conjecture (weight falls by a factor of about 5x to 10x per splice, measured) and names the two facts it needs, one of which is the non-coin bookkeeping.

**Clone-test evidence** (about 4,000 fixed pasts, re-run thousands of times; files clone_test_*.csv):
- The random-walk constant fails for some pasts (edge pasts, 2.5–4×), but a constant C ≈ 1.7 works and doesn't grow with N.
- Drift is bounded.
- Near-maximum time is 1.3–1.5× the random walk at worst.

## Large-N simulation results (halt-free runs plus coupling identity)

| N | machines | one halt | Busy Beaver count |
|---|---|---|---|
| 10³ | 10,000 | 15.8% | 24.4% |
| 10⁶ | 3,640 | 31.9% ± 0.3 | 43.5% ± 0.3 |
| 10⁷ | 189 | 36.1% ± 1.3 | 48.1% ± 1.4 |
| 10⁸ | 139 | 40.6% ± 1.5 | 52.4% ± 1.7 |

- The share rises about 5 points per factor of 10 in N, still at 10⁸.
- The early trap hazard falls with N (×0.57–0.79 per decade below x = 0.35), and so does the late hazard up to x ≈ 0.5.
- Rough limit from the late hazard: 0.42–0.51 with one halting transition, 0.55–0.63 for the Busy Beaver count, both on the low side.
- Copied runs: mean 4.6–4.7; tail about k⁻². Long runs are narrow sweeps, not loops. (Corrected in `STEP_B.md`: the tail falls faster than any power, plus a plateau of trap-like starts.)

The 10⁸ runs were still in progress, seeds 5001–5200 (two streams; data/h_1e8.txt holds the 139 finished). To continue, run seeds after the last ones in that file. Rerun any seed that was interrupted, rather than skipping it, because slow machines use more of the table.

## Bundle contents

- `src/`: every C program. The main ones:
  - `tm0big.c`: halt-free simulator with exact cycler and translated-cycler deciders. Usage: `tm0big N samples budget_mult seed`; env TAPEHALF.
  - `tm0stop.c`: the same, stopping at x = XSTOP.
  - `clone*.c`: clone tests. `clone6.c` is the latest (drift, near-maximum, history slope).
  - `runs*.c`: copied-run statistics.
  - `exactm.c`, `coins.c`: exact conditional run-length law past by past, and the coin-matching tallies (see `STEP_B.md`).
  - `mfac.c` / `mind*.c`: term A factors on machine paths.
  - `reach2.c`: reachable-set concentration.

  Build with `gcc -O3 -march=native -o X X.c -lm`.
- `data/`: raw run outputs. h_N.txt lines are `M class used visited steps`, where class 1 = cycler, 2 = translated, 3 = undecided (budget or tape), 4 = stopped at XSTOP. Files:
  - h_* (full runs): 10², 10³, 10⁴, 10⁵, 10⁶ (with h_1e6_more), 10⁷ (h_1e7 plus h_1e7_b), 10⁸ (h_1e8);
  - s035_* (batches stopped at x = 0.35);
  - coin* (trap-count experiments).
- `results/`: every CSV and figure sent in the chat, plus the Claude Science notebook and log of recorded cells.
- `raw_other.zip` (separate file): the remaining raw text outputs from earlier experiments, kept for completeness.

## Suggested first steps in the project

1. Prove the bounded conditional mean copied-run length, perhaps via averaging over the uniformly drawn starting state.
2. Formalise the comparison with an elephant random walk with weak memory, for which central limit theorems are known.
3. Optionally, more 10⁸ runs. Each takes minutes to hours, uses about 2.5 GB of memory, and two can run at once.

# Lean formalization: random Turing machines

Machine-checked versions of the results proved so far in the random-machines
project, which asks what share of `N`-state, 2-symbol Turing machines (blank
tape) have halting independent of ZFC as `N → ∞`.

Lean 4.37.1 with Mathlib v4.37.1. There is no `sorry` and no custom axiom. Every
main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

## What is formalized

| Result | Lean name | File |
|---|---|---|
| Machine model: `n` states, 2 symbols, bi-infinite tape; halting is a `none` table entry | `Table`, `HTable`, `Table.Halts`, `HTable.used` | `Machine.lean` |
| **Coupling lemma.** Turning keys `S` of a halt-free table into halts gives a machine that halts iff `S` meets `U` | `HTable.halts_withHalts_iff` | `Coupling.lean` |
| **Exact formula, one halting transition:** `P(halt) = E\|U\| / 2N` | `one_halt_prob` (counting form `card_one_halt_halts`) | `Coupling.lean` |
| The one-halt model is the uniform distribution on tables with exactly one `none` | `OneHalt.toTable_injective`, `OneHalt.range_toTable` | `Coupling.lean` |
| **Exact formula, independent halts:** `P(no halt \| H) = (1-p)^\|U\|`, so `P(halt) = 1 - E[(1-p)^\|U\|]` | `bernoulli_no_halt_fixed`, `bernoulli_no_halt` | `Coupling.lean` |
| **Reachability certificate is sound:** if every halting entry sits at a state unreachable from the start, the machine never halts | `Table.not_halts_of_haltsUnreachable` | `Reachability.lean` |
| `θ` exists, is the unique positive root of `θ = 1 - e^(-2θ)`, and `0.796 < θ < 0.798` | `theta`, `theta_eq`, `theta_unique`, `theta_gt`, `theta_lt` | `Theta.lean` |
| Non-halting shares: `1 - θ = e^(-2θ) ∈ (0.202, 0.204)` and `e^(-θ/2) > 0.67` | `one_sub_theta_bounds`, `exp_neg_half_theta_gt` | `Theta.lean` |
| **Reachability ceiling.** Given the random-graph limit (a hypothesis, see below), eventually at most 79.8% of one-halt machines neither halt nor carry the certificate | `undecidable_share_le` | `Theta.lean` |
| **Padding: simulation.** A table that copies `M` on `k` of its states (start state to start state) runs exactly like `M` | `run_of_extends`, `halts_iff_of_padded` | `Padding.lean` |
| **Padding: count.** At least `(N-1)⋯(N-k+1) · (4N+1)^(2(N-k))` of the `(4N+1)^(2N)` tables are padded copies of `M`, a share of order `N^-(k+1)` | `card_padded_ge` | `Padding.lean` |
| **Lazy revelation, exact:** `P(s₀, …, s_t all distinct) = (N-1)⋯(N-t) / N^t` | `card_fresh` | `Birthday.lean` |
| **Birthday floor:** `E\|U\| ≥ ⌊√N⌋ / 2`, so `P(halt) ≥ ⌊√N⌋ / 4N` with one halting transition | `expected_used_ge`, `one_halt_prob_ge` | `Birthday.lean` |

## What is not formalized, and why

* **The random-graph limit.** The statement that the reachable set of a random
  digraph with 2 out-arrows per state has size `θN + o(N)` is the standard
  exploration argument (as in Karp 1990). It is stated as the hypothesis
  `ReachabilityLimit` (for the one-halt model). `undecidable_share_le` is proved
  from it, and nothing else depends on it. This is the next thing to formalize.
* **The ZFC step itself.** Lean proves the mathematical facts. The step from
  "certified" or "halts" to "ZFC decides it" is meta-level: a halting run, or a
  finite reachability search, is a ZFC proof. Likewise, padding preserves
  independence because ZFC proves `T.Halts ↔ M.Halts` by the simulation argument
  formalized here. Lean does not formalize provability in ZFC, and no explicit
  independent machine (such as the 745-state one) is built in.
* **Constants.** The birthday floor is proved with the constant `1/4`
  (`P(halt) ≥ ⌊√N⌋ / 4N`), not the asymptotic `0.63/√N` from the exact birthday
  integral. The rate, `1/√N`, is the same.
* **Models.** The exact formulas are stated for one halting transition and for
  independent halts with any `p`. The independent-halts statement takes "uniform
  halt-free table plus independent halting set" as the model. The Busy Beaver
  count model (`p = 1/(N+1)`) is the case `p = 1/(N+1)` of it.
* **Open steps.** The stuck lemma, the random-walk lemma for machine paths,
  steps (A) and (B), and the confinement lemma are unproved on paper, so they
  are left out.

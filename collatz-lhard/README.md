# Formalizing "Collatz prediction is L-hard" in Lean

The draft *A proposed L-hardness proof for Collatz prediction* (research draft, 19 December 2026; the PDF is in the
project files as `collatz_logspace.pdf`) claims that

> F(x) = T^bitlength(x)(x) mod 2, with T(x) = x/2 or (3x+1)/2, is L-hard under nonuniform TC0 many-one reductions.

This folder explores formalizing it in Lean.  It has two parts:

- `lean/`: the exact, finite parts, in core Lean 4.34 with no Mathlib (the same setup as the rest of the repository).
  Check with `lean/check.sh` (CI job `collatz-lhard`).
- `mathlib/`: the analytic parts, a Lake project on Lean 4.37 and Mathlib v4.37.0.  Check with `mathlib/check.sh`,
  which downloads the prebuilt Mathlib from `cache.mathlib.org` (CI job `collatz-lhard-mathlib`).

Each part has an `Axioms.lean` that prints the axioms of every main theorem: only `propext`, `Classical.choice` and
`Quot.sound`.  There is no `sorry` and no `native_decide`.

## What is proved

| Draft | Lean | Statement |
|---|---|---|
| §2, eq. (2) | `Basic.shift` | `T^k(x + 2^k h) = T^k(x) + 3^(u_k(x)) h`, same odd count, for all integers `x`, `h` |
| §2, eq. (2) | `Basic.affine_form` | `2^k T^k(x) = 3^(u_k(x)) x + G` with `0 ≤ G ≤ 3^k − 2^k` |
| §4.2, App. A | `Basic.pair_step`, `Finite.pstep_sound` | the one-step update of a pair `Y = 3^d X + c`: `d' = d + y − x`, `c' = (3^y c + y − 3^d' x)/2` |
| Lemma 2 | `Finite.lemma2_path`, `descend`, `unmerge`, `launch_up`, `launch_down` | the special path `(1,1) → (2,2) → (2,1) → (1,−1) → (0,−1)`, the descent step, both launches for every gap `d` |
| §5 Step 2 | `Finite.switch`, `switch_swaps` | `T⁷(74 + 128q), T⁷(75 + 128q), T⁷(76 + 128q) = 17 + 27q, 16 + 27q, 17 + 27q` with 3 odd steps, for every `q` |
| §6 | `Finite.prefix_steps` | `T⁶(64q + b) = 9q + c` for the six pairs, every `q` |
| §6 "Matching the length" | `Finite.seed_length` | for every `K ≥ 1` and every residue `y` there is a seed `x` with exactly `K + 6` bits and `F(x) = T^K(y) mod 2` |
| App. A, absorption | `Finite.mod8_table` | the mod-8 table, for every quotient `q` and every higher bits `h` |
| App. B | `Twelve.blockA`, `blockB` | the two blocks act on the records `1 + 3^i H` as the stated permutations, for every higher bits |
| App. B | `Twelve.Block.comp`, `runs_every_word` | blocks compose; for **every** word in A and B, some residue makes the Collatz map carry slot `i` to its image under the word |
| App. B | `Twelve.tw_transposition`, `transpositions` | `(AB)^21 = (10 11)`; every transposition of the twelve slots is an explicit word (66 conjugates, kernel-checked) |
| §6, ORD walk | `Ord.ord_walk_small` | the walk with uncomputation ends at `(0,0,[a precedes b])` for every line on 1–5 vertices and every `a`, `b` (3,447 cases; the draft's script does 6 vertices); for every line see `OrdWalk.walk_correct` below |

### The Mathlib part (`mathlib/CollatzLHard/`)

| Draft | Lean | Statement |
|---|---|---|
| Lemma 1, App. A | `Valuation` | `ν₂(3^d − 1)` is `1` for odd `d` and `2 + ν₂(d)` for even `d` |
| Lemma 1 | `Fourier.parseval`, `shift_energy` | Parseval on `ZMod N`; the energy of a shift is `Σ_h (2 − 2 Re ψ(hc)) \|f̂(h)\|²` |
| Lemma 1 | `Fourier.geom_bound` | `\|Σ_{c<Q} ψ(hc)\| ≤ N/(2\|h\|)` (Jordan's inequality) |
| Lemma 1 | `Fourier.lemma1_concentration` | an antiperiodic ±1 function whose shifts `c < Q` change it by at most `ε` in square mean has mass `≥ 1 − ε` on odd frequencies `\|h\| ≤ M`, when `N ≤ QM` |
| Lemma 1 | `Parity.lemma1_fourier_claim` | **the Fourier claim of Lemma 1 for the Collatz parity function**, from estimate (1) stated as a hypothesis (the fraction of residues whose trajectories from `x` and `x + c` have not met within `t` steps) |
| Lemma 1 | `Lemma1.orbit_injective`, `card_exceptional_le` | the orbit of an odd frequency under ×3 mod `2^(t+1)` has `2^(t−1)` elements; the exceptional set `E` has at most `\|B\|/θ` elements |
| Lemma 1, (6) | `Lemma1.projection_lower`, `l1_ge_of_l2` | the triangle-inequality step and the `L² → L¹` step of (6) |
| Lemma 1, end | `Tracking.ball_subset_convexHull`, `exists_inner_le_of_ball_subset` | "for every unit `λ` an increment with `⟪λ,u⟫ ≥ ρ`" is the same as "the ball of radius `ρ` lies in the convex hull" (separation of convex sets) |
| §4.1 | `Tracking.path_tracking` | **path tracking**: with Lemma 1's increments and the target moving at speed `ρ/4`, the error stays at most `c/ρ + δ` forever |
| §5 Step 3 | `Tracking.interval_dist_sq_le`, `bounded_of_drift` | the interval-distance fact and the drift bound behind the `V`-recursion |
| App. A | `AppendixA.disp_step`, `U_step`, `rho_lt_one` | the displacement update gives `U' ≤ A U + 1` with `A = 3^(x/2)/√2`, and `E A = (1+√3)/(2√2) < 1` |
| App. A | `AppendixA.wait_low`, `wait_high` | the valuation steps behind the waiting time `d_j + 3` |
| Lemma 1 | `Probability.chernoff_count` | Hoeffding for fair bits, as a count: at most `2^L exp(−2a²/L)` strings have `≥ L/2 + a` ones |
| Lemma 1 | `Probability.binomial_residue_le` | the residue-class bound for a fair walk, `Σ_{k ≡ c (m)} C(r,k) ≤ 2^r/m + 2·2^r/√(r+1)`, from a general bound for unimodal sequences and `C(2n,n)²(2n+1) ≤ 16ⁿ` |
| Lemma 1 | `Probability.bias_density`, `bias_gain` | the biased step: the density `1 − sgn g` keeps the low bits uniform, and the expected gain is half the mean of `\|g\|` |
| §2, Lemma 1 | `Terras.pv_bij`, `pv_affine_bij` | Terras' bijection: the first `L` parities of `b + 3^a H` are a bijection of `H mod 2^L`, so each record's parity stream is fair |
| Lemma 1 | `Terras.odd_count_tail`, `Assembly.odd_count_low` | Hoeffding for each record's odd count (both tails), as used for the count bounds `0.4L ≤ u_i ≤ 0.6L` |
| Lemma 1 | `Conditional.cond_gain` | the biased block's gain given the first `J` bits: every unfixed step averages out (Terras), the biased step gives `½ E\|g\|` |
| Lemma 1 | `Assembly.weighted_gain`, `lemma1_core` | the density over `H mod 2^L` for a random start `J ∈ [W, 2W)`, its exact weighted gain, the violating residues, and separation: **Lemma 1 from (6) and "good exponents with probability ≥ 1/2"** |
| Lemma 1, (6) | `Bound6.norm_fhat_affine`, `bound6`, `bound6_gfun` | dilation by `3^(A_i)` moves Fourier mass, `3^(2^(t−1)) ≡ 1 mod 2^(t+1)`, and **the bound (6)**: `N⁻¹ Σ_v \|Σ λ_i f_i(v)\| ≥ (a/√m − b√m)²/√m` at good exponents |
| Lemma 1 | `Occupation.occ_le_srw` | **the occupation bound** for a chain whose statistic moves ±1 at predictable disagreements: occupation ≤ (max expected wait) × (simple walk's occupation) |
| Lemma 1 | `PairChain.pr_eq_count`, `wait_le` | two records as such a chain (probabilities = counts over `V mod 2^n`); the expected wait for a disagreement is at most `κ + 2` when `2^κ ‖ 3^(A₁) − 3^(A₂)` |
| Lemma 1 | `Reaching.exists_exact_val`, `prw_residue_le`, `pair_occ_le` | `κ ≤ 2 + log₂\|A₁ − A₂\|`; the walk visits a residue class mod `P` with probability `≤ 2/P + 2/√(r+1)`; the expected time a pair spends in `E` |
| **Lemma 1** | `Lemma1Final.lemma1` | **Lemma 1 as the draft states it, from estimate (1)**: with `Coalescence C₀` (estimate (1)) as a hypothesis, there is `K` such that for `L(w) = 4^(K(⌊log₂ w⌋+1))`, every `C` and all large `w`, any `1 ≤ m ≤ w` records with integer offsets, `a_i ≤ w^C` and `\|a_i − a_j\| > L`, have the ball of radius `w^(−4)` in the convex hull of their permitted odd-count vectors |
| §6, ORD walk | `OrdWalk.walk_correct` | **the walk with uncomputation decides ORD for every line** (any list of distinct vertices, any `a`, `b` on it) |
| §6, readout | `Section6.readout` | **the two-label readout**: for `X = b + 3^a H`, `Y = c + 3^d H`, `a ≠ d`, some `j ≤ 2 + log₂\|a − d\|` and a residue mod `2^(j+1)` give the two labels opposite parities at time `j`, in either orientation |
| §6, packing | `Section6.packing`, `seed_mod` | the unrolled substitution `H₀ = Σ_j 2^(K_j) 3^(−S_j) r_j + 2^K 3^(−S_m) H_m` (any commutative ring), and the parity after `K` steps depends only on the seed mod `2^(K+1)` |
| Lemma 1 | `Lemma1Explicit.lemma1_explicit` | **Lemma 1 for integer offsets with explicit parameters**: from the Fourier mass on `T` (the Fourier claim) and finite inequalities between `m, t, W, L, D_max, ρ`, the ball of radius `ρ` lies in the convex hull of the permitted odd-count vectors |
| §2, (3)–(4) | `TwoAdic.chunk`, `Tn_cast`, `un_eq_int` | the Collatz map on `ℤ_[2]` (agreeing with the integer map), the substitution `H = r + 2^k 3^(−s) H'` sending `b + 3^a H` to `T^k(b + 3^a r) + 3^(a + u − s) H'`, and odd counts depend only on the value mod `2^L` |
| **Lemma 1**, 2-adic offsets | `Lemma1Adic.lemma1_adic` | Lemma 1 for offsets `b_i ∈ ℤ_[2]` (so also `Z[1/3]`) and exponents in any window `[c, c + w^C]` |
| §2, (5) | `Records.relation5` | **the integer relation (5)**: two records `3^α H₀`, `3^β H₀` after any `t` steps, with exponents differing by `d`, satisfy `Y = 3^d X + c` with `c ∈ ℤ` (via (2) on `ℤ_[2]` and "dyadic and 2-adically integral is an integer") |
| §5 Step 2, (8) | `Records.switch`, `spectator_offset` | **the switch on 2-adic records**: for `b + 3^a H`, `b + 1 + 3^a H` there is `r₀ < 128` such that the residues `r₀` and `r₁ = r₀ + 3^(−a)` (seven steps, `s = 3`) give the same two output forms `17 + 27q + 3^a H'`, `16 + 27q + 3^a H'`, interchanged; a spectator's two starting values differ by `3^(a_i − a)` |
| **Lemma 2** | `Lemma2.lemma2_equal`, `lemma2_launch`, `lemma2`, `reach_sound` | **Lemma 2 with its cost bound**: from distinct records `(d, c)`, equal exponents with records differing by one in at most `200 (1 + d + log₂(2 + \|c\|))²` steps, then gap `R` in at most `2R` more, with either record on top; `reach_sound`: the integer records really follow the path when the lower record's parities are prescribed |

So every finite, exact computation in the draft is now a theorem for all values of its free parameters, and the
Appendix B constant-width machine is proved to run any word.  **Lemma 1 is proved from estimate (1)** (`lemma1`), also
for 2-adic offsets (`lemma1_adic`), and **Lemma 2 is proved with its cost bound** (`lemma2`).  The 2-adic record model
(substitution (3)–(4), relation (5), the switch and (8)) is in place.  Still open: Appendix A's probabilistic part
(estimate (1) and its unequal-exponent extension), and the assembly of Proposition 1 (Steps 1, 3, 4, 5) and Theorem 1.

## Feasibility of the rest

The remaining proof splits into four kinds of work, with very different costs.

**1. More exact algebra (core Lean, tractable).**
- `ν₂(3^d − 1)` is 1 for odd `d` and `2 + ν₂(d)` for even `d` (used in Lemma 1 and Appendix A).
- The integer relation (5): two labels of one history differ by `Y = 3^d X + c` with `c` an integer.  Needs a model of
  records `b + 3^a H` with `b ∈ Z[1/3]`.  The cleanest choice is to work modulo `2^M` throughout, with `three_pow_inv`
  (already proved) supplying the inverses of 3, rather than building `Z[1/3]`.
- The packing identity of §6: unrolling the substitutions `H = r + 2^k 3^(−s) H'` into one sum mod `2^(K+1)`.
  `Twelve.Block.comp` is the constant-width special case.
- The two-label readout of §6, and the full Lemma 2 algorithm with its `O((1 + d + log|c|)^2)` cost bound.
- The ORD walk for every `n`, not just `n ≤ 5`: a combinatorial induction on the line.
Estimate: 1,000–2,000 lines.

**2. The skeleton of Sections 4–6, with Lemma 1 and estimate (1) as hypotheses.**  State Lemma 1 and the coalescence
estimate as Lean hypotheses (not axioms) and prove from them: path tracking (§4.1), the controlled swap (Proposition 1,
Steps 1–5), and Theorem 1 in the concrete form "for every ORD instance the packed seed answers it".  This is exactly
the scale bookkeeping (L, R = w²⁰L⁴, D = R³⁰, A = R²⁰, hold R³⁸, block R³⁵) that a human reader is most likely to get
wrong, so it is where a formalization adds the most.  Every `o(·)` claim has to become an explicit inequality for
`w ≥ w₀`.  The probabilistic part of Step 4 (merging) is a counting argument over residues mod `2^n` plus Hoeffding.
Estimate: 3,000–5,000 lines, and it needs real arithmetic (logs, square roots), so Mathlib in practice.

**3. Appendix A, the coalescence estimate.**  All probability here is over the uniform residue `H mod 2^n`, so it can
be done as finite averages over `ZMod (2^n)` without measure theory.  The ingredients are the gap random walk, visit
counts before absorption, the `O((p+1)/√n)` return tail, the supermartingale bound with `ρ = (1+√3)/(2√2)`, absorption
from a finite set, and the `√log|z|` start.  Each is standard, but there are many of them.
Estimate: 3,000–5,000 lines with Mathlib (`Real.sqrt`, `Finset` sums, maybe `MeasureTheory` martingales).

**4. Lemma 1, steering.**  Done, from estimate (1) (about 2,900 lines in `mathlib/`): Fourier analysis on
`Z/NZ`, the dilation argument, the occupation bound with waiting times, Hoeffding, and separation of convex sets.

**Not worth formalizing:** the complexity-theoretic wrapper.  Lean has no library for L, TC0 or nonuniform reductions.
The useful formal statement is the concrete one: an explicit seed formula (a sum of advice constants selected by the
input bits, then the six-step prefix) answers ORD on every instance.  That the formula is TC0-computable
(Hesse–Allender–Barrington) and that ORD is L-complete (Etessami) stay as citations.

**Total:** roughly 10,000–17,000 lines, nearly all of it in parts 2–4, which need Mathlib.  The Mathlib subproject
is `mathlib/` (its own `lakefile.toml` and CI job; the cloud environment allows `cache.mathlib.org`).  In a fresh
container, elan cannot reach `release.lean-lang.org`, so install the toolchain zip from GitHub releases and
`elan toolchain link leanprover/lean4:v4.37.0 <dir>` before `lake exe cache get`.

## Plan

1. **Done:** the finite lemmas and Appendix B, and in Mathlib: Lemma 1's Fourier claim from estimate (1), its
   exceptional-set count and the deterministic steps of (6), the convex-hull form, path tracking (§4.1), and the
   deterministic steps of Appendix A.
2. **Done: Lemma 1 from estimate (1)** (`lemma1`, via `lemma1_explicit`), also for 2-adic offsets (`lemma1_adic`).
3. **Part 1: done.**  `ν₂(3^d − 1)`, the packing identity, the readout, the ORD walk for all `n`, the 2-adic record
   model with relation (5) and the switch, and Lemma 2 with its cost bound.
4. **Part 2, the skeleton**, with Lemma 1 and (1) as hypotheses.  This is the step most likely to find an error, if
   there is one, so it goes before the analytic lemmas.
5. **Part 3, Appendix A**, the probabilistic part, discharging estimate (1).

If the aim is to settle whether the draft is right, step 4 matters most.  It checks every scale and every inequality
of Sections 4–5 against the two analytic lemmas as stated, at about a third of the total cost.

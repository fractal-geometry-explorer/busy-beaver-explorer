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
| §4.1 on records | `Steering.track`, `phase`, `histB_hold` | path tracking on lists of 2-adic records `(b_i, a_i)` with steering chunks `(L, L/2, r)`; a *phase* (linear path, then a hold) ends within `E = δ²/ρ + δ` of its target; the history bound `B_t` of §5 Step 1 contracts to `2(3/2)^L` under restricted chunks |
| §5 Step 2 | `Swap.step2` | normalize the active pair by Lemma 2, switch (residues `r₀`, `r₀ + 3^(−a)`), launch to gap `R`: the two settings give the same active records, swapped, with `\|c\| ≤ β + 3^d β` |
| §5 Step 3 | `Swap.amp_one`, `amp` | **the V-recursion**: steering the active pair and the separated spectator copies keeps `V ≤ (K/ρ)² + K` at every chunk, every record moving at most `L/2` per chunk |
| §5 Step 4 | `Swap.copies`, `count_nomerge`, `step4` | a spectator's two copies at the cut satisfy `Y = 3^p X + z` with `z ∈ ℤ`, `2^n \|z\| ≤ \|D\| + 3^n + 3^(p+n)`; the union bound (Hoeffding for both parts, the unequal-exponent estimate for merging) gives **one block residue merging every spectator** |
| **Proposition 1** | `Prop1.prop1_explicit` | **the controlled adjacent swap**: from a list at an instruction boundary, two programs with the same chunk lengths and centering parameters, differing in one residue, send it to `Y` and `Y ∘ swap`, `Y` again at the boundary; every scale condition is an explicit hypothesis |
| §6 | `Theorem1.compose`, `pack_select`, `readout_Z2`, `theorem1_core` | **Theorem 1, core form**: any word of conditional adjacent swaps is realized by one program family; the packed seed is `c₀ + Σ_t [b_t] δ_t`; its parity after `K` steps says which of two labels the start label reaches |
| §5 scales | `Theorem1.scales_of_R`, `scales_draft` | **every scale condition of Proposition 1 holds** for `ρ = w⁻⁴`, `R = w²⁰L⁴`, `D = R³⁰`, amplification `A = R²⁰`, a block of `R³² + R³⁵` bits with deviations `R¹⁷, R¹⁸`, phases of `4w⁵R³⁰` chunks and a hold of `R³⁶` chunks, for all large `w` |
| **Prop. 1, Thm 1** | `Theorem1.prop1_draft`, `theorem1_draft` | Proposition 1 and Theorem 1 (core form) **at the draft's scales**, from estimate (1) and the unequal-exponent estimate of Appendix A as hypotheses, with instruction cost polynomial in `w` |
| §6, ORD as a word | `OrdSwap.walk_word`, `ord_perm`, `wordPos_length` | the walk on `n` vertices as conditional transpositions of the labels `4v + 2d + f` (vertex swap, edge moves, flip, toggle), each an adjacent-swap word; the positions depend only on `n`, the input only sets the control bits; at most `8n(4n³ + 5n² + 8n)` swaps |
| **§6, ORD reduces to parity** | `OrdSwap.ord_hard` | **for every `n`, one seed family `c₀ + Σ_t [b_t] δ_t` and one step count `T`, chosen from `n` alone, decide ORD on `n` vertices**: for every line `π` and every `a`, `b` on it, the parity after `T` steps of the seed selected by the instance's bits is `[a precedes b]`, from estimate (1) and the unequal-exponent estimate as hypotheses |
| App. A, the chain | `Chain.meet_iff`, `count_alive` | the pair `Y = 3^p X + Z` as a chain driven by fair bits (ties put the even input first); meeting with balanced odd counts by time `n` is absorption at `(0, 0)`, and by Terras' bijection the residues `h mod 2^n` that have not met are counted by the chain's survival probability |
| App. A, framework | `Chain.Ex`, `Cost`, `cost_le`, `markov_alive` | finite-horizon means over bit strings; **every probabilistic step is an explicit potential with a one-step inequality** (no optional stopping or measure theory) |
| App. A, holding | `Potential.H_hold`, `sum_d_le` | the holding potential (a bounded function of `ν₂ Z`) drops by one per holding step at every level; `Σ_{j≤M} ν₂(3^j − 1) ≤ 3M` (Legendre) |
| App. A, return time | `Potential.G_lap`, `Exc_drift` | the Green function `2 min(p, j)` of the gap walk, weighted by the holding bounds: below level `M` each step of an excursion costs one, and the potential is `O(pM)` |
| App. A, return displacement | `Return.L_drift_pos`, `L_level0` | `L = θ^p U + Γ(p) + θ^p H` (`θ = 9/10`) is a supermartingale during an excursion and equals `U` at level `0`; one step from level `0` gives `E L ≤ ρ U + C₀`: the draft's `E U_σ ≤ ρ U₀ + C₀` |
| App. A, absorption | `Return.shrink`, `xi_small`, `xi_drift` | from level `0` at most three steps reach level `0` with smaller `\|Z\|` (the mod-8 table in the chain's terms; `Z = ±1` need three steps), so absorption from `\|Z\| ≤ N` has probability `≥ 64^(−N)` |
| App. A, tail | `Tail.PhiT_drift`, `tail` | combining the three potentials: **`Pr(τ ≥ n) ≤ C (1 + p + U₀)/√n`** |
| **App. A** | `Coalescence.tail_log`, `coalescenceU`, `coalescence` | **the coalescence estimates, proved**: `Pr(τ > n) ≤ C (1 + p + √log(2 + \|z\|))/√n` (after `O(log \|z\|)` warm-up steps), which is `CoalescenceU` (used in Step 4) and estimate (1) (used in Lemma 1) |
| **§6, unconditional** | `Coalescence.ord_hard_unconditional` | **`ord_hard` with both estimates discharged: no hypotheses remain** |
| §6, "Matching the length" | `Integer.seedOf`, `seedOf_spec` | an **explicit** function: `seedOf K y` has exactly `K + 6` binary digits and `F (seedOf K y) = T^K(y) mod 2`, for every `K ≥ 0` and every integer `y` |
| **§6, on natural numbers** | `Integer.ord_hard_integer` | **for every `n` there are `T` and natural numbers `c₀, δ_t < 2^(T+1)`, chosen from `n` alone, such that `x = seedOf T (c₀ + Σ_t [b_t] δ_t)` has exactly `T + 6` binary digits and `F x = [a precedes b]` for every ORD instance on `n` vertices** |
| §6, six candidates | `Reduction.exists_good`, `ord_integer` | the same step without division or a case split on the sum: with `9⁻¹`, `3^D` and the six prefix pairs folded into natural-number advice `A_0, …, A_5`, `Δ_t`, the six candidates `X_i = (A_i + Σ_t [b_t] Δ_t) mod 2^(t+8)` have: some `X_i` has exactly `t + 7` binary digits, and every `X_i` with `t + 7` digits has `F(X_i) = [a precedes b]` |
| wrapper, circuit model | `Circuit.Thr`, `Thr.bit` | `Thr d s f`: `f` is computed by a circuit of linear threshold gates of depth `≤ d` with `≤ s` gates; **every binary digit of `A + Σ_t [y_t] w_t` is a depth-2 threshold circuit with `2m + 3` gates** (iterated addition, any weights) |
| wrapper, selection | `Circuit.Thr.select` | the first of six such sums (mod `2^(M+2)`) that has exactly `M + 1` digits, digit by digit, in depth 6 |
| wrapper, input | `TC0.ordBits_src`, `srcList_thr` | **every control bit is one bit of the instance** (successor matrix entry, `v = a`, `v = b`) **or a constant**, and which one depends on `n` alone |
| wrapper, size | `TC0.cost_poly` | the step count of `ord_hard_unconditional` (with `w = w₀ + 8n`) is at most `C n^e` |
| **wrapper** | `TC0.collatz_ord_tc0` | **there are `C`, `e` such that for every `n ≥ 1` there are `N ≤ C n^e` output bits, each a threshold circuit of depth `6` with at most `C n^e` gates over the instance bits, and for every ORD instance on `n` vertices the number `x` they spell has exactly `N` binary digits and `F(x) = [a precedes b]`** |

So every finite, exact computation in the draft is now a theorem for all values of its free parameters, and the
Appendix B constant-width machine is proved to run any word.  **Lemma 1** (`lemma1`, also for 2-adic offsets),
**Lemma 2 with its cost bound** (`lemma2`), **Proposition 1 and Theorem 1 at the draft's scales** (`prop1_draft`,
`theorem1_draft`) and the **ORD walk as a word of conditional adjacent swaps** are proved, and **Appendix A's
coalescence estimates are proved** (`coalescence`, `coalescenceU`).  So the draft's main construction holds with no
hypotheses: `ord_hard_unconditional` says that for every `n` one seed family `c₀ + Σ_t [b_t] δ_t` and one step count
`T`, chosen from `n` alone, decide ORD on `n` vertices through the parity after `T` Collatz steps.  No step of the draft
failed; every scale inequality of Section 5 holds for `R = w²⁰L⁴`, `D = R³⁰`.

The step from the 2-adic seed to a natural number of the right bit length is `Integer.ord_hard_integer` (added by the
referee pass, see `REFEREE.md`).  **The complexity wrapper is now formal as well, up to two citations**
(`TC0.collatz_ord_tc0`, explained in `TC0.md`): ORD on `n` vertices many-one reduces to `F` by a family of circuits of
linear threshold gates of depth 6 and size polynomial in `n`, whose only non-uniform part is the advice constants.
The two facts that stay citations are that such families are TC⁰ in the majority-gate sense (Goldmann, Håstad,
Razborov 1992; or Chandra, Stockmeyer, Vishkin 1984 for iterated addition directly), and that ORD is L-complete
(Etessami 1997).  Every multiplication in the chain is by an advice constant, so the Hesse–Allender–Barrington theorem
is not needed.

Two small adjustments, neither affecting the argument: the hold that contracts the history bound sits at the end of
each instruction (after Step 5) instead of in Step 1, so the boundary invariant includes `B_t ≤ 3(3/2)^L`; and
Step 3 steers up to `2m` records, so Lemma 1 is used with `w ≥ 2m` (the draft's "the number of records is at most
`w`").

## The original feasibility estimate

Kept for the record; all four parts below are now done (about 10,800 lines in `mathlib/`).  The proof split into four
kinds of work, with very different costs.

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

**3. Appendix A, the coalescence estimate (done, without measure theory: each martingale step became an explicit
potential).**  All probability here is over the uniform residue `H mod 2^n`, so it can
be done as finite averages over `ZMod (2^n)` without measure theory.  The ingredients are the gap random walk, visit
counts before absorption, the `O((p+1)/√n)` return tail, the supermartingale bound with `ρ = (1+√3)/(2√2)`, absorption
from a finite set, and the `√log|z|` start.  Each is standard, but there are many of them.
Estimate: 3,000–5,000 lines with Mathlib (`Real.sqrt`, `Finset` sums, maybe `MeasureTheory` martingales).

**4. Lemma 1, steering.**  Done, from estimate (1) (about 2,900 lines in `mathlib/`): Fourier analysis on
`Z/NZ`, the dilation argument, the occupation bound with waiting times, Hoeffding, and separation of convex sets.

**Not worth formalizing** (the estimate at the time; the circuit part was formalized later in a small self-contained
model, see `TC0.md`)**:** the complexity-theoretic wrapper.  Lean has no library for L, TC0 or nonuniform reductions.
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
4. **Part 2, the skeleton: done** with Lemma 1 and (1) as hypotheses: Proposition 1 and Theorem 1 at the draft's
   scales.  No scale inequality failed.  The ORD walk as a swap word, and the reduction `ord_hard`.
5. **Part 3, Appendix A: done.**  The coalescence estimates are proved by explicit potentials over finite horizons
   (about 1,750 lines), so `ord_hard_unconditional` has no hypotheses.

If the aim is to settle whether the draft is right, step 4 mattered most.  It checks every scale and every inequality
of Sections 4–5 against the two analytic lemmas as stated, at about a third of the total cost.

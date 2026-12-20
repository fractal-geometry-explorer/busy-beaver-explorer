# Formalizing "Collatz prediction is L-hard" in Lean

The draft *A proposed L-hardness proof for Collatz prediction* (research draft, 19 December 2026; the PDF is in the
project files as `collatz_logspace.pdf`) claims that

> F(x) = T^bitlength(x)(x) mod 2, with T(x) = x/2 or (3x+1)/2, is L-hard under nonuniform TC0 many-one reductions.

This folder explores formalizing it in Lean.  It holds what is already proved (core Lean 4.34, no Mathlib, the same
setup as the rest of the repository), an assessment of what the rest would take, and a plan.

Check everything with `lean/check.sh` (about 30 s after the shared library is built; CI runs it in the `collatz-lhard`
job of `tests.yml`).  `lean/Axioms.lean` prints the axioms of every main theorem: only `propext`, `Classical.choice`
and `Quot.sound`.  There is no `sorry` and no `native_decide`.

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
| §6, ORD walk | `Ord.ord_walk_small` | the walk with uncomputation ends at `(0,0,[a precedes b])` for every line on 1–5 vertices and every `a`, `b` (3,447 cases; the draft's script does 6 vertices) |

So every finite, exact computation in the draft is now a theorem for all values of its free parameters, and the
Appendix B constant-width machine is proved to run any word.  None of this touches the parts the earlier review
flagged as risky: Appendix A's rate, Lemma 1 and the scale bookkeeping of Sections 4–5.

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

**4. Lemma 1, steering.**  It needs Fourier analysis on `Z/NZ` (Parseval, geometric sums), the dilation argument by
powers of 3, the random-walk occupation bound, Hoeffding, and separation of convex sets in `R^m` (Mathlib has geometric
Hahn–Banach).  Estimate: 3,000–5,000 lines with Mathlib.

**Not worth formalizing:** the complexity-theoretic wrapper.  Lean has no library for L, TC0 or nonuniform reductions.
The useful formal statement is the concrete one: an explicit seed formula (a sum of advice constants selected by the
input bits, then the six-step prefix) answers ORD on every instance.  That the formula is TC0-computable
(Hesse–Allender–Barrington) and that ORD is L-complete (Etessami) stay as citations.

**Total:** roughly 10,000–17,000 lines, nearly all of it in parts 2–4.  Parts 2–4 need Mathlib.  This session's network
cannot reach the Mathlib build cache (`lakecache.blob.core.windows.net` and its successors are blocked), and building
Mathlib from source on a 4-core container takes hours per session.  So before part 2 starts, either the cache host is
allowed or the project accepts a much slower build.  The rest of the repository is core-only, so a Mathlib
subproject would need its own `lakefile` and CI job.

## Plan

1. **Done:** the finite lemmas and Appendix B above.
2. **Part 1** in core Lean, next: `ν₂(3^d − 1)`, records modulo `2^M`, the packing identity, the readout, Lemma 2 with
   its cost bound, and the ORD walk for all `n`.  This pins down the exact statement of the reduction.
3. **Part 2, the skeleton**, with Lemma 1 and (1) as hypotheses.  This is the step most likely to find an error, if
   there is one, so it goes before the analytic lemmas.
4. **Part 3, Appendix A**, then **part 4, Lemma 1**, discharging the hypotheses.

If the aim is to settle whether the draft is right, step 3 matters most.  It checks every scale and every inequality
of Sections 4–5 against the two analytic lemmas as stated, at about a third of the total cost.

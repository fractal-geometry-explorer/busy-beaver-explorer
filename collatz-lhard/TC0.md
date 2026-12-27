# The complexity wrapper: ORD reduces to Collatz prediction in constant depth

The draft's final claim is that `F(x) = T^bitlength(x)(x) mod 2` is L-hard under nonuniform TC⁰ many-one reductions.
`ord_hard_unconditional` proves the construction; this note records what is now also proved in Lean about the
*reduction as a circuit*, and the two steps that remain citations.

## What Lean proves (`mathlib/CollatzLHard/TC0.lean`, theorem `collatz_ord_tc0`)

> There are constants `C`, `e` such that for every `n ≥ 1` there are `N ≤ C n^e` Boolean functions
> `out_0, …, out_(N−1)` of the instance bits, each computed by a circuit of linear threshold gates of depth at most 6
> with at most `C n^e` gates, such that for every line `π` through the vertices `0, …, n − 1` and all `a`, `b` on it,
> the number `x = Σ_j 2^j out_j` has exactly `N` binary digits and `F(x) = 1` if `a` precedes `b`, `0` otherwise.

The terms, as Lean defines them:

- **Instance bits** (`OrdVar`, `ordEnc`): `edge u w` (vertex `w` comes right after `u` on the line), `isA v`
  (`v = a`), `isB v` (`v = b`).  That is the successor matrix and the two query vertices in unary: `n² + 2n` bits.
- **Circuits** (`Circuit.Thr d s f`): an inductive predicate.  Inputs and constants have depth 0.  A gate takes any
  list of circuits of depth `≤ d` with integer weights `w_j` and an integer threshold `θ`, and outputs
  `[θ ≤ Σ_j w_j y_j]`; it has depth `d + 1`.  The size `s` counts gates as in a formula (a shared gate is counted once
  per use), so it also bounds the number of wires between gates.
- **Output** (`ofBits`): `out_0` is the lowest digit.  The length `N` depends on `n` only, as a many-one reduction
  to a problem whose step count is the input length needs.
- **Nonuniform**: the circuit for `n` contains the advice constants `A_0, …, A_5` and `Δ_t` (as weights and
  thresholds).  They exist by `ord_hard_unconditional`; nothing is claimed about computing them.

## How the circuit works

1. **Control bits are projections** (`ordBits_src`).  The ORD word has `m ≤ 136 n⁴` conditional adjacent swaps.  The
   control bit of each is a constant or a single instance bit: edge moves read `edge u w`, the flag toggle reads
   `isB v`, the vertex swap reads `isA v` (constant `false` for `v = 0`), flips are constant `true`.
2. **No division, no multiplication of two inputs** (`Reduction.ord_integer`).  The seed is doubled, so the step count
   `K = t + 1` is positive.  For each of the six prefix pairs `(b_i, c_i)` of Section 6 (`T⁶(64q + b_i) = 9q + c_i`),
   the candidate is `X_i = 64 q_i + b_i` with `9 q_i + c_i ≡ 2 · 3^D (c₀ + Σ_t [b_t] δ_t) (mod 2^(t+2))`.  Solving for
   `q_i` multiplies by `9⁻¹`, a 2-adic constant, so it only changes the advice:

       X_i = (A_i + Σ_t [b_t] Δ_t) mod 2^(t+8),   A_i = 64 · rep(9⁻¹(2·3^D c₀ − c_i)) + b_i,   Δ_t = 64 · rep(9⁻¹·2·3^D δ_t).

   `exists_good`: some `X_i` has exactly `t + 7` digits (among the two or three representatives of the residue in
   `[9·2^t, 18·2^t)` one is not divisible by 3, and its remainder mod 9 names the pair).  Every `X_i` with `t + 7`
   digits is a correct seed: `T^(t+7)(X_i) = T^(t+1)(9 q_i + c_i)`, whose parity is the ORD answer.
3. **One digit of a selected sum in depth 2** (`Thr.bit`).  Digit `k` of `S = A + Σ_t [y_t] w_t` only depends on
   `S' = (A mod 2^(k+1)) + Σ_t [y_t] (w_t mod 2^(k+1))`, which is below `(m + 1) 2^(k+1)`.  The first layer has the
   `2(m + 1)` gates `[S' ≥ (2q + 1) 2^k]` and `[S' ≥ (2q + 2) 2^k]` for `q ≤ m`; the top gate adds them with signs
   `+1`, `−1` and asks for a total `≥ 1`.  The signed sum telescopes to the digit (`tele`).
4. **Choosing the candidate** (`Thr.select`).  `X_i` has `t + 7` digits iff digit `t + 6` of the sum is 1 and digit
   `t + 7` is 0: one gate over two digit circuits (depth 3).  "Candidate `i` is good and no earlier one is" is one
   gate over the six tests (depth 4).  Output digit `j` is an OR over `i` of (first-good `i`) AND (digit `j` of
   candidate `i`): depths 5 and 6.  Size per output digit: `811 + 504 m` gates.
5. **Size** (`cost_poly`).  With `w = w₀ + 8n`, the step count is at most `6·10⁶ · P⁴¹` for
   `P = (2w)^(20 + 8K₀)`, a polynomial in `n` (of astronomically large degree; see `REFEREE.md` for the size of
   `K₀`).

The weights in the circuit are natural numbers below `2^(t+8)` and the thresholds are below `(m + 2) 2^(t+8)` in
absolute value, so they have polynomially many bits.  Lean does not track this (it follows from reading `Thr.bit`),
and the cited theorem below does not need it.

## The two steps that stay citations

1. **Polynomial-size, constant-depth circuits of linear threshold gates are TC⁰.**  TC⁰ is usually defined with
   majority gates (all weights ±1).  Goldmann, Håstad and Razborov, *Majority gates vs. general weighted threshold
   gates*, Computational Complexity 2 (1992) 277–300, prove that a polynomial-size depth-`d` circuit of threshold
   gates with arbitrary weights is simulated by a polynomial-size depth-`d + 1` circuit of majority gates.  So the
   family above has majority depth at most 7.  (For this circuit one can also bypass that theorem: the only gates
   with large weights are the comparisons in step 3, and those compute digits of an iterated sum, which Chandra,
   Stockmeyer and Vishkin, *Constant depth reducibility*, SIAM J. Comput. 13 (1984) 423–439, put in majority-TC⁰
   directly.)
2. **ORD is L-complete.**  Etessami, *Counting quantifiers, successor relations, and logarithmic space*, J. Comput.
   System Sci. 54 (1997) 400–411: deciding whether `a` precedes `b` in a line given by its successor relation is
   complete for L under quantifier-free projections.  The encoding here (successor matrix, `a` and `b` in unary) is
   AC⁰-equivalent to any standard one.  One caveat to keep in mind when quoting the result: the Lean theorem covers
   inputs that *are* lines on `0, …, n − 1` with `a`, `b` on them (ORD as a promise problem), which is the form in
   which ORD is L-hard.

With these two, `collatz_ord_tc0` gives: every language in L many-one reduces to `F` by nonuniform TC⁰ circuits
(compose the reduction to ORD with the circuits above; both are constant depth).  The Hesse–Allender–Barrington
theorem on division and iterated multiplication, which the draft cites, is not needed: every multiplication in the
chain is by an advice constant.

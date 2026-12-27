# The reachability ceiling, written out

**Statement.** Among random N-state, 2-symbol Turing machines started on a blank tape, the share whose halting
question is independent of ZFC is at most

- θ + O(√(log N / N)) ≈ **79.7%** in the Busy Beaver count and with exactly one halting transition,
- 1 − e^(−θ/2) + O(√(log N / N)) ≈ **32.9%** with independent halts,

where θ = 0.7968121300… is the positive root of θ = 1 − e^(−2θ).

Everything below is proved in full. Nothing is cited except McDiarmid's bounded-differences inequality.
`src/ceiling_check.py` recomputes every number and checks every inequality that has a constant in it
(output at the end; `results/ceiling_exact.csv`).

This replaces the line "routine but not written out (Karp 1990)" in the README. Karp's theorem is about the digraph
with independent edges, where a vertex reaches a large set only with probability about θ and otherwise reaches a
handful of vertices. Here every state has exactly two outgoing transitions, so the exploration cannot die young and the
reachable share is close to θ with probability 1 − O(N⁻²).
The proof is the same exploration idea, but it is short enough to give directly.

## 1. Models and the sealed event

States are 1, …, N and the start state is 1. The table has 2N entries (q, b): state q reading symbol b. An entry is
either HALT or a triple (write, move, next state).

- **Busy Beaver count (BB).** Each entry is uniform over the 4(N + 1) triples with next state in {1, …, N, H};
  next state H means HALT. This is the uniform measure on all (4N + 4)^(2N) tables.
- **One halting transition (ONE).** One entry, uniform among the 2N, is HALT. The others are uniform over 4N triples.
- **Independent halts (IND).** Each entry is HALT with probability 1/(4N + 1), otherwise uniform over 4N triples.

All three can be sampled in the same two stages.

1. Draw a **halt-free table** M₀: all 2N entries independent and uniform over the 4N triples.
2. Independently of M₀, draw a set 𝓗 of entries and replace them by HALT, giving M. In BB each entry joins 𝓗
   independently with probability p = 1/(N + 1). In IND the same with p = 1/(4N + 1). In ONE, 𝓗 is one uniform entry.

**State graph.** G(M) has an edge q → q′ for every non-halting entry (q, b) whose next state is q′. R(M) is the set of
states reachable from state 1 in G(M). Write R₀ = R(M₀) and τ = |R₀|.

**Definition.** M is **sealed** if no HALT entry (q, b) has q ∈ R(M).

**Lemma 1 (sealed machines are settled).** If M is sealed, M does not halt, and ZFC proves it. Hence
{independent of ZFC} ⊆ {not sealed} ∖ {halting}.

*Proof.* By induction on n, the state of M after n steps is in R(M): it starts in state 1, and if the state q after
n steps is in R(M), the entry used next belongs to q, so it is not HALT (sealed), and its next state is a successor of q
in G(M), which is in R(M). So no HALT entry is ever used. For a concrete table, R(M) is found by a finite search and
the induction is a proof in Peano arithmetic, hence in ZFC. A machine whose non-halting ZFC proves is not independent,
and neither is a machine that halts (the finite run is a proof). ∎

No assumption about ZFC is needed: if ZFC were inconsistent no statement would be independent.

## 2. Reduction to the halt-free table

**Lemma 2 (coupling).** M is sealed if and only if no entry of 𝓗 belongs to a state of R₀.

*Proof.* G(M) is G(M₀) with the edges of 𝓗 removed, so R(M) ⊆ R₀.

(⇐) If no entry of 𝓗 belongs to a state of R₀, none belongs to a state of R(M) ⊆ R₀.

(⇒) Suppose some entry of 𝓗 belongs to a state of R₀. Among such states pick q* at the least distance d from state 1
in G(M₀), and a shortest path 1 = v₀ → v₁ → … → v_d = q*. Each edge of the path leaves a state at distance less than d,
and by the choice of q* those states own no entry of 𝓗. So the whole path survives in G(M), q* ∈ R(M), and q* owns a
HALT entry: M is not sealed. ∎

**Corollary 2.1 (exact formulas).** Since 𝓗 is independent of M₀,

| model | P(sealed) |
|---|---|
| ONE | 1 − E[τ]/N |
| BB | E[(1 − 1/(N + 1))^(2τ)] |
| IND | E[(1 − 1/(4N + 1))^(2τ)] |

*Proof.* Given M₀, the states of R₀ own exactly 2τ entries. In ONE the HALT entry is uniform among 2N, so it avoids them
with probability 1 − τ/N. In BB and IND each of the 2τ entries stays out of 𝓗 independently with probability 1 − p. ∎

So everything depends on the law of τ, the number of states reachable from the start in a table with no HALT.

## 3. The law of τ

In M₀ the 2N next states are independent and uniform on {1, …, N}.

**Lemma 3 (exploration).** Let Y₁, Y₂, … be independent and uniform on {1, …, N}, and let D_m be the number of
distinct elements of {1, Y₁, …, Y_m}. Then τ has the same law as

  τ′ = min{ j ≥ 1 : D₂ⱼ ≤ j }.

*Proof.* Explore G(M₀) from state 1. Keep a list of discovered states, initially (1). For j = 1, 2, …: if fewer than
j states have been discovered, stop; otherwise look at the two entries of the j-th discovered state, call their next
states Y₂ⱼ₋₁ and Y₂ⱼ, and append to the list those not yet on it. Each state is examined at most once, and which state is
examined j-th depends only on entries examined earlier, so given everything seen before step j the pair (Y₂ⱼ₋₁, Y₂ⱼ) is
uniform and independent of it. Continue the sequence past the stopping step with fresh uniform draws; the whole sequence
is then independent and uniform. After j steps the list has D₂ⱼ states, of which j have been examined, so D₂ⱼ ≥ j + 1
while an unexamined state remains, and the exploration stops at the first j with D₂ⱼ = j. At that moment every listed
state has both successors on the list, and every listed state was reached from state 1, so the list is R₀ and τ = j. ∎

**Lemma 4 (occupancy).** For 0 ≤ m ≤ 2N and N ≥ 2,

  E[D_m] = N − (N − 1)(1 − 1/N)^m,  0 ≤ E[D_m] − N(1 − e^(−m/N)) ≤ 3,

and for every s > 0, P(D_m − E[D_m] ≥ s) ≤ exp(−2s²/m) and P(D_m − E[D_m] ≤ −s) ≤ exp(−2s²/m).

*Proof.* Each state other than 1 is missed by all m draws with probability (1 − 1/N)^m, which gives the mean. Next,
E[D_m] − N(1 − e^(−m/N)) = N(e^(−m/N) − (1 − 1/N)^m) + (1 − 1/N)^m. The first term is ≥ 0 because 1 − u ≤ e^(−u). Since
ln(1 − u) ≥ −u − u² for 0 ≤ u ≤ 1/2, (1 − 1/N)^m ≥ e^(−m/N)·e^(−m/N²) ≥ e^(−m/N)(1 − m/N²), so the first term is at most
m/N ≤ 2; the second is at most 1. Finally D_m is a function of the m independent draws and changes by at most 1 when
one draw changes, so McDiarmid's inequality gives the two tail bounds. ∎

Let g(u) = 1 − e^(−2u) − u. It is strictly concave with g(0) = 0 and g′(0) = 1, so it has exactly one positive root, θ,
with g > 0 on (0, θ) and g < 0 beyond. Since e^(−2θ) = 1 − θ, the slope there is g′(θ) = 2e^(−2θ) − 1 = −(2θ − 1) = −γ with
γ = 0.5936…. Lemma 4 says E[D₂ⱼ] − j = N·g(j/N) + [0, 3]: the exploration has a surplus of about N·g(j/N) unexamined
states after j steps, and it stops when the surplus runs out, at j ≈ θN. The next two lemmas make this precise.

**Lemma 5 (no early stop).** For N ≥ 22, P(τ ≤ N/22) ≤ 74/N² + 1024/N³. In particular it is at most 100/N² for N ≥ 41.

*Proof.* Call Yᵢ a repeat if Yᵢ ∈ {1, Y₁, …, Yᵢ₋₁}; then D₂ⱼ = 1 + 2j − (repeats among the first 2j draws), so D₂ⱼ ≤ j
means at least j + 1 repeats among 2j draws. Given the earlier draws, Yᵢ is a repeat with probability Dᵢ₋₁/N ≤ i/N ≤ 2j/N.
A union bound over the positions of j + 1 repeats gives

  P(D₂ⱼ ≤ j) ≤ C(2j, j + 1)·(2j/N)^(j+1) ≤ 4^j (2j/N)^(j+1) = (2j/N)(8j/N)^j =: bⱼ.

b₁ = 16/N² and b₂ = 1024/N³. The function j·ln(8j/N) is decreasing for j ≤ N/(8e), and N/22 < N/(8e), so for
3 ≤ j ≤ N/22 we have (8j/N)^j ≤ (24/N)³ and 2j/N ≤ 1/11; there are at most N/22 such j, so they contribute at most
(N/22)(1/11)(24³/N³) < 58/N². Sum over j. ∎

(The true value is P(τ ≤ N/22) = (1 + o(1))/N², the chance that both transitions of the start state return to it.)

**Theorem 6 (concentration of the reachable share).** For N ≥ 41 and every ε > 0,

  P(|τ/N − θ| > ε) ≤ 100/N² + (N + 2)·exp(−ε²N/400).

*Proof.* If γεN < 6 then ε²N < 36/(γ²N) < 103/N, so N·exp(−ε²N/400) ≥ N·e^(−0.26/N) ≥ 1 and there is nothing to prove.
Assume γεN ≥ 6.

*Upper side.* Let j* = ⌊(θ + ε)N⌋. If j* ≥ N then τ ≤ N ≤ (θ + ε)N always. Otherwise τ/N > θ + ε implies τ > j*, hence
D_(2j*) ≥ j* + 1. By concavity g lies below its tangent at θ, so g(j*/N) ≤ −γ(j*/N − θ) ≤ −γ(ε − 1/N), and by Lemma 4
E[D_(2j*)] ≤ j* + N·g(j*/N) + 3 ≤ j* − γεN + 4. So D_(2j*) exceeds its mean by at least γεN − 3 ≥ γεN/2, and Lemma 4
(with m = 2j* ≤ 2N) bounds the probability by exp(−γ²ε²N/4) ≤ exp(−ε²N/12).

*Lower side.* τ/N < θ − ε means τ = j for some j < (θ − ε)N. Those with j ≤ N/22 are covered by Lemma 5. For
N/22 < j < (θ − ε)N, concavity on [1/22, θ] gives g(u) ≥ g(1/22)·(θ − u)/(θ − 1/22) ≥ 0.055(θ − u) ≥ (θ − u)/20
(g(1/22) = 0.04144…), so E[D₂ⱼ] − j ≥ N·g(j/N) ≥ εN/20, and the event D₂ⱼ ≤ j has probability at most
exp(−2(εN/20)²/(2j)) ≤ exp(−ε²N/400). There are fewer than N such j.

Adding: 100/N² + N·exp(−ε²N/400) + exp(−ε²N/12) ≤ 100/N² + (N + 2)·exp(−ε²N/400). ∎

**Corollary 6.1.** |E[τ]/N − θ| ≤ 40√(ln N / N) + 102/N² for N ≥ 41, and more generally for every function F on [0, 1]
with |F(u) − F(v)| ≤ Λ|u − v| and |F| ≤ 1, |E[F(τ/N)] − F(θ)| ≤ 40Λ√(ln N / N) + 204/N².

*Proof.* Take ε = 40√(ln N / N), so exp(−ε²N/400) = N⁻⁴ and the bound of Theorem 6 is at most
100/N² + (N + 2)N⁻⁴ ≤ 102/N². Off that event |F(τ/N) − F(θ)| ≤ Λε; on it the difference is at most 2 (at most 1 for
F(u) = u). ∎

The constants are crude. The exact values in section 5 show the true error is of order 1/N.

## 4. The ceiling

**Theorem 7.** As N → ∞, with error O(√(log N / N)) in each line,

| model | P(sealed) → | = | P(independent of ZFC) ≤ |
|---|---|---|---|
| ONE | 1 − θ | 0.2031878700 | θ = 0.7968121300 |
| BB | e^(−2θ) = 1 − θ | 0.2031878700 | θ = 0.7968121300 |
| IND | e^(−θ/2) | 0.6713893446 | 1 − e^(−θ/2) = 0.3286106554 |

*Proof.* ONE: Corollary 2.1 and Corollary 6.1 with F(u) = u. BB: (1 − 1/(N + 1))^(2τ) = F_N(τ/N) with
F_N(u) = exp(2Nu·ln(1 − 1/(N + 1))). Since −1/N ≤ ln(1 − 1/(N + 1)) ≤ −1/(N + 1), F_N is 2-Lipschitz, takes values in
[0, 1], and |F_N(θ) − e^(−2θ)| ≤ 2θ/(N + 1). Apply Corollary 6.1. IND is the same with F_N(u) = exp(2Nu·ln(1 − 1/(4N + 1))),
which is 1/2-Lipschitz and within 1/N of e^(−u/2). The last column is Lemma 1. The identity e^(−2θ) = 1 − θ is the equation
defining θ, which is why BB and ONE share a limit. ∎

**Remarks.**

1. *The bound is exactly what reachability gives.* Theorem 7 is a limit, not just an inequality, for P(sealed). Lowering
   the ceiling needs machines settled for another reason. Halting machines are the obvious ones (Lemma 1 already
   subtracts them): a constant floor on halting, the aim of the survival lemma, would lower 79.7% by that constant.
2. *Finite N.* In the exact computation below, P(sealed) is above its limit at every N from 10 to 3,000 in all three
   models, so there the ceiling holds with no error term. This is computed, not proved for all N.
3. *Spread.* The exact standard deviation of τ/N times √N tends to 0.5222, which is
   √(e^(−2θ) − (1 + 2θ)e^(−4θ))/γ, the occupancy variance at m = 2θN divided by the slope γ. The simulated spread in
   `results/reachable_concentration.csv` (0.52 to 0.53) agrees. The central limit theorem behind that formula is not
   proved here; Theorem 6 is all the ceiling uses.
4. *State graph only.* Sealed looks only at which states can follow which. A finer static search (which symbols a
   reachable state can actually read) would settle some more machines. How many is not worked out here.

## 5. Check

`python3 src/ceiling_check.py results/ceiling_exact.csv` (45 s) computes the exact law of τ by dynamic programming on
Lemma 3, the exact sealed shares of Corollary 2.1, and checks Lemma 5 and Theorem 6 against them. It also draws tables
directly in each model and searches the machine's own graph, which tests Lemmas 2 and 3 and not just the arithmetic
after them (40,000 tables for N ≤ 100, 8,000 up to 1,000, 2,000 at 3,000; each simulated share must fall within 4.5
standard errors of the exact one).

| N | E[τ]/N | sd·√N | ONE exact (simulated) | BB exact (simulated) | IND exact (simulated) |
|---|---|---|---|---|---|
| 10 | 0.777408 | 0.5899 | 0.22259 (0.2233) | 0.24443 (0.2441) | 0.68419 (0.6854) |
| 30 | 0.790290 | 0.5778 | 0.20971 (0.2124) | 0.21637 (0.2166) | 0.67564 (0.6769) |
| 100 | 0.795481 | 0.5345 | 0.20452 (0.2033) | 0.20655 (0.2112) | 0.67241 (0.6735) |
| 300 | 0.796405 | 0.5261 | 0.20359 (0.1991) | 0.20427 (0.1985) | 0.67171 (0.6795) |
| 1,000 | 0.796694 | 0.5234 | 0.20331 (0.2023) | 0.20351 (0.2056) | 0.67149 (0.6745) |
| 3,000 | 0.796773 | 0.5226 | 0.20323 (0.2080) | 0.20329 (0.2135) | 0.67142 (0.6720) |
| limit | 0.796812 | 0.5222 | 0.20319 | 0.20319 | 0.67139 |

N·|E[τ]/N − θ| settles near 0.118, and N²·P(τ ≤ N/22) near 1.00, as the parenthesis after Lemma 5 predicts.

# Referee report on "A proposed L-hardness proof for Collatz prediction"

23 December 2026.  An adversarial review of the draft (19 December 2026) as it is recorded in this folder.

**Verdict.**  I found no error.  The construction, as formalized, proves: for every `n` there are a step count `T`
and natural-number constants, chosen from `n` alone, such that every ORD instance on `n` vertices is answered by
`F(x)` for an `x` of exactly `T + 6` bits computed from the instance by a selected sum and a fixed arithmetic
function (`Integer.ord_hard_integer`, new in this review).  What separates that from the draft's headline is one
routine step that is argued on paper below and not formalized (the map is a threshold circuit) and one citation
(Etessami).

**The main limit of this review.**  The draft's PDF (`collatz_logspace.pdf`) is not in the project files any more, so
I could not read the draft's own wording.  "The draft" below means the statements as this folder's `README.md` and
Lean files record them.  Anything the PDF claims that the README does not mirror is unreviewed: the exact wording of
the main theorem, the constants the draft itself states, what it uses Hesse–Allender–Barrington for, and its script
`collatz_ladder.py`.

## 1. What the truth of the result now rests on

1. **The Lean kernel and Mathlib.**  I rebuilt both parts from a clean checkout: `mathlib/check.sh` (Lean 4.37,
   Mathlib v4.37.0, 4 minutes with the prebuilt Mathlib) and `lean/check.sh` with the build cache off (Lean 4.34).
   Both end in `ALL CHECKED`.  All 117 printed theorems of the Mathlib part depend only on `propext`,
   `Classical.choice`, `Quot.sound`.  There is no `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`,
   `extern` or `opaque` in either part, and no `set_option` that weakens checking.
2. **Eight small definitions**, which are all that the final statement mentions.  I read each one against what it
   should mean:
   - `Collatz.par`, `T`, `Tn` on integers: `x/2` or `(3x+1)/2`, iterated.  Correct.
   - `bitlength x = ⌊log₂ x⌋ + 1`, `F x = par (Tn (bitlength x) x)`.  Correct.
   - `seedOf` (explicit, computable; evaluated on 1,800 inputs with `#eval`, and re-implemented in Python).
   - `selSumN`: the sum of the constants whose bit is set.
   - `precedes π a b`: `a` comes strictly before `b` in the list `π` (so `a = b` gives 0).
   - `ordBits n π a b`: every bit is `true`, or one of the three input literals "`w` follows `u` on the line",
     "`v = b`", "`v = a` and `v ≠ 0`" (from `opEdges`, `opFlip`, `opToggle`, `opSwapV`, each bit copied along its
     transposition's adjacent swaps by `expand`).  No bit depends on anything as hard as the answer.
   - `wordPos n`, `draftCost K w`, `Lw K w`: only in the size bound.
3. **The order of the quantifiers.**  `T`, `c₀`, `δ_t` are chosen after `n` (and `w`) and before the instance.  The
   bound on `T` is a polynomial in `n` for the fixed constant `K` (section 4).
4. **Not formal:** section 3.

## 2. Lemma by lemma: the strongest attack and what survived

Scripts are in `referee/`.  "Lean" means a theorem for all values of the parameters; a numerical attack on such a
statement can only test that the Lean statement means what the draft means, and that is what the numbers are for.

| Claim | Strongest attack | Outcome |
|---|---|---|
| §2 shift law, affine form | Negative and 100-bit `x`, `h` through every identity below (`finite.py`). | Survived.  Lean, all integers. |
| §5 Step 2, seven-step switch `74, 75, 76 ↦ 17, 16, 17` | 2,005 values of `q` up to ±10³⁰.  Search for other residues with the same pattern. | Survived.  The pattern also occurs at `88, 89, 90`, so the draft's residue is one of two below 128. |
| §6 six-step prefix and "Matching the length" | The Lean lemma `seed_length` needed `K ≥ 1` and only said "there is an `x`".  As an existence statement that is weak: an `x` of any length with `F x = 0` and one with `F x = 1` always exist.  Attack: write the choice as an explicit function and test every residue. | Survived, and strengthened.  `seedOf` is explicit, covers `K = 0`, and is right for every residue modulo `2^(K+1)` for `K ≤ 10` and for random `K` up to 3,000 (`finite.py`); `seedOf_spec` proves it for all `K`, `y`. |
| App. A mod-8 table | 300 × 20 values of `(q, h)`. | Survived.  Lean. |
| Lemma 2 (reach equal exponents, then launch) | Not attacked on its own.  Its moves run on real numbers inside the end-to-end test below. | Lean, with the cost bound `200 (1 + d + log₂(2 + |c|))²`. |
| App. B, twelve slots | Recomputed both blocks on 200 values of the higher bits; `(AB)²¹`; closure of its conjugates. | Survived.  `(AB)²¹ = (10 11)`, 66 conjugates. |
| Estimate (1), App. A: `Pr(not met by t) ≤ C₀ √((1 + log(2 + c))/(t + 1))` | Offsets chosen to hurt: powers of 2 (the two paths share their first parities), `3¹²⁶ − 1`, offsets as long as the horizon (`2^(t/8)`, `2^(t/2) + 1`).  Monte Carlo of the statement exactly as Lean has it, `t` = 1,000, 4,000, 16,000 (`coal_mc.py`). | Survived.  The ratio to the bound is largest for `c = 1` and `3` (7.6 ± 0.6 and 8.9 ± 0.6 at 4,000; 10.5 ± 2.0 and 7.8 ± 1.7 at 16,000) and smaller for every structured offset (1.7 to 4.1).  No growth with `c`.  Exact enumeration for `t ≤ 20` says nothing: almost no pair has met by then. |
| Unequal-exponent estimate: `≤ C (1 + p + √log(2 + |z|))/√n` | Gaps `p` up to 40, `z = 0`, `−1`, `2²⁰⁰` (`coal_mc.py`). | Survived.  Ratios 0.7 to 5.1, falling as `p` grows. |
| **Lemma 1** (steering) | The period of 3.  If two exponents differ by a multiple of `2^(L−2)`, then `3^(a_i) ≡ 3^(a_j)` modulo `2^L`, the two records have the same parities for all `L` steps, and the convex hull is flat: the lemma would be **false**.  `lemma1_probe.py` shows it at `L = 16`: the support in direction `(−1, 1)/√2` is 1 for small gaps, 0.71 at gap `2^(L−3)` and exactly 0 at gap `2^(L−2)`. | Survived, because of one hypothesis: the exponents lie in a window of polynomial width (`a_i ≤ w^C` in `lemma1`, `c ≤ a_i ≤ c + w^C` in `lemma1_adic`), far below `2^(L−2)`.  Separation by more than `L` alone is not enough.  Proposition 1 supplies the window with `C = 602 + 360K`.  If the draft states Lemma 1 without the window, it should add it. |
| §4.1 path tracking, Proposition 1, the scales of §5 | Cannot be run at the draft's scales (blocks of `R³⁵` bits).  Logical attack on the statement `prop1_draft`: do the two programs really differ in one residue only, with equal lengths, and does the output satisfy the input's invariant, so that instructions compose? | Survived.  The statement gives `Pre ++ (7, 3, r) :: Post` for `r = r₀, r₁`, outputs `Y` and `Y ∘ swap`, and `Bdry` and `HistB` again for `Y`.  Three places where Lean differs from the draft as the README records it, all harmless: the contracting hold sits at the end of the instruction; Lemma 1 is used with `w ≥ 2m`; the hold is `R³⁶` chunks (the README's older estimate says `R³⁸`). |
| §6 packing: the seed is `c₀ + Σ_t [b_t] δ_t` | Feed the compiled `n = 3` machine 40 random bit vectors that come from no ORD instance and test the affine formula modulo `2^(K+1)` (`e2e.py`). | Survived, 40 of 40.  Lean: `pack_select`. |
| §6 ORD walk with uncomputation | `a = b`, endpoints, every line.  Is the answer leaked into the control bits? | Survived.  Lean for every line (`walk_correct`); the bits are single literals. |
| Theorem 1 end to end | All 54 instances on 3 vertices as real integers: seeds from the project's compiler at practical scales, but `F` recomputed by a plain loop, the answer from the definition, and the bit length checked (`e2e.py`). | Survived.  54 of 54, every seed 44,712 bits.  (This tests the chain of ideas on real numbers, not the draft's existence proofs.) |

## 3. The part that is not formal: is the reduction a threshold circuit?

The chain for a language `A` in L, with what each step needs:

1. `A` reduces to ORD by a quantifier-free projection (Etessami, *Counting quantifiers, successor relations, and
   logarithmic space*, JCSS 1997).  I checked this against the paper's abstract from memory and a bibliographic
   record, not against the paper's text.  Lean's ORD (a line through all `n` vertices, given by its successor
   relation, and two vertices) is that problem.
2. Control bits: single literals of the ORD instance; "`v = a`" is an AND of `log n` literals if `a` is given in
   binary.
3. `y = c₀ + Σ_t [b_t] δ_t`: an iterated sum of at most `32n⁴ + 40n³ + 64n² + 1` numbers of `T + 1` bits.  Iterated
   addition is in TC⁰ (Chandra, Stockmeyer, Vishkin 1984).
4. `seedOf T y`: the low `T + 1` bits of `y`; one comparison; a residue modulo 3 and one modulo 9 (counting bits
   with periodic weights); adding one of three constants; division of a multiple of 9 by 9, which is a
   multiplication by the constant `9⁻¹` modulo a power of 2, again an iterated sum.  All in TC⁰.
5. The advice is `T`, `c₀` and the `δ_t`: polynomially many bits.

So the reduction is a nonuniform TC⁰ many-one reduction, and no step needs Hesse–Allender–Barrington: nothing is
divided or multiplied except by advice constants.  A later patch (`lhard-tc0-wrapper.patch`, theorem
`collatz_ord_tc0` in `mathlib/CollatzLHard/TC0.lean`, see `TC0.md`) states this step in Lean by a different route
(six candidate seeds instead of `seedOf`); it was written after this review and is not reviewed here.

## 4. How large the polynomial is

`T ≤ |wordPos n| · draftCost K w + …`, and `draftCost K w` is about `w^(720 + 290K)`.  In the Lean proof
`K = max(17, ⌈3,200,000 · C₀²⌉)` with `C₀ = 2 C_t`, and `C_t` contains the absorption weight `64^(N₀)` with
`N₀ = ⌈(28804/(1 − ρ))²⌉ ≈ 7.1 × 10¹¹`.  So the proved `K` is about `2^(8.6 × 10¹²)`, and the threshold `w₀` is at least
`2^(288 (362K + 610))`.  If the true constant in estimate (1) is near the measured 10, `K` would be about
3 × 10⁸ and the exponent about 10¹¹.  Either way it is a polynomial, which is all L-hardness needs, but any sentence
in the draft that suggests moderate exponents should be checked against this.

## 5. What I did not do

- Read the PDF (see the top).
- Check Etessami's theorem beyond its statement.
- Formalize section 3.
- Attack Lemma 2, path tracking or the V-recursion numerically on their own; they are covered by Lean and exercised
  by the end-to-end run only at practical scales.

## Reproduce

```sh
collatz-lhard/mathlib/check.sh                       # Lean, Mathlib part (prints the axioms)
collatz-lhard/lean/check.sh                          # Lean, core part
python3 collatz-lhard/referee/finite.py              # under 1 s
python3 collatz-lhard/referee/lemma1_probe.py 16     # 1 s
python3 collatz-lhard/referee/coal_mc.py 800         # 40 s
python3 collatz-lhard/referee/e2e.py 3 8             # 70 s
```

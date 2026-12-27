import CollatzLHard.Lemma1Final
import CollatzLHard.TwoAdic

/-!
# Lemma 1 for 2-adic offsets and integer exponents

The draft states Lemma 1 for records `X_i = b_i + 3^(a_i) H` with `b_i ∈ Z[1/3]`; after centering the exponents may be
any integers.  `lemma1_adic` gives the statement for offsets in `ℤ_[2]` (which contains `Z[1/3]`) and exponents in
a window `[c, c + w^C]`: odd counts over `L` steps depend only on the offsets modulo `2^L` (`un_eq_int`), and
multiplying `H` by the unit `3^c` permutes the residues, so `lemma1` applies to integer representatives.
-/

namespace Collatz.Adic

open Finset

variable {m : ℕ} (b : Fin m → Z2) (a : Fin m → ℤ)

/-- The centred odd-count vector of the 2-adic records at `H`. -/
noncomputable def uvecA (L : ℕ) (H : Z2) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 _).symm (fun i => (un L (b i + p3 (a i) * H) : ℝ) - L / 2)

/-- The count bounds. -/
def PermittedA (L : ℕ) (H : Z2) : Prop :=
  ∀ i, (2 / 5 : ℝ) * L ≤ un L (b i + p3 (a i) * H) ∧ (un L (b i + p3 (a i) * H) : ℝ) ≤ (3 / 5 : ℝ) * L

/-- **Lemma 1** for 2-adic offsets and integer exponents, from estimate (1). -/
theorem lemma1_adic (C0 : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) :
    ∃ K : ℕ, 17 ≤ K ∧ ∀ C : ℕ, ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ {m : ℕ} (b : Fin m → Z2) (a : Fin m → ℤ) (c : ℤ), 1 ≤ m → m ≤ w →
      (∀ i, c ≤ a i ∧ a i ≤ c + (w ^ C : ℕ)) → (∀ i j, i ≠ j → (Lw K w : ℤ) < |a i - a j|) →
      Metric.closedBall 0 (1 / (w : ℝ) ^ 4) ⊆
        convexHull ℝ (uvecA b a (Lw K w) '' {H | PermittedA b a (Lw K w) H}) := by
  obtain ⟨K, hK17, hK⟩ := lemma1 C0 hC0 hcoal
  refine ⟨K, hK17, fun C => ?_⟩
  obtain ⟨w0, hw0⟩ := hK C
  refine ⟨w0, fun w hw m b a c hm1 hm ha hsep => ?_⟩
  set L := Lw K w
  -- integer data
  choose n hn using fun i => exists_int_rep L (b i)
  set a' : Fin m → ℕ := fun i => (a i - c).toNat with ha'
  have ha'eq : ∀ i, ((a' i : ℕ) : ℤ) = a i - c := fun i => Int.toNat_of_nonneg (by linarith [(ha i).1])
  have h1 := hw0 w hw (fun i => ((n i : ℕ) : ℤ)) a' hm1 hm
    (fun i => by have := ha'eq i; have := (ha i).2; omega)
    (fun i j hij => by rw [ha'eq, ha'eq]; rw [show a i - c - (a j - c) = a i - a j by ring]; exact hsep i j hij)
  refine h1.trans (convexHull_mono ?_)
  rintro _ ⟨H, ⟨_, hP⟩, rfl⟩
  have hu : ∀ i, un L (b i + p3 (a i) * (p3 (-c) * (H : Z2))) =
      Collatz.un L (((n i : ℕ) : ℤ) + 3 ^ a' i * (H : ℤ)) := by
    intro i
    apply un_eq_int
    have e : b i + p3 (a i) * (p3 (-c) * (H : Z2)) - ((((n i : ℕ) : ℤ) + 3 ^ a' i * (H : ℤ) : ℤ) : Z2) =
        b i - (n i : Z2) := by
      rw [← mul_assoc, ← p3_add, show a i + -c = ((a' i : ℕ) : ℤ) by rw [ha'eq]; ring, p3_nat]
      push_cast; ring
    rw [e]; exact hn i
  refine ⟨p3 (-c) * (H : Z2), ?_, ?_⟩
  · intro i; rw [hu i]; exact hP i
  · ext i
    simp only [uvecA, uvec, WithLp.equiv_symm_apply, hu i]
    rfl

end Collatz.Adic

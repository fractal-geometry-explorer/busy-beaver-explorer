import TM.FairShare

/-!
# Counting pairs of numbers on lines

For machines whose state is a pair of numbers `(a, b)`: sums over all pairs of sizes `a + b = N, ..., N + M - 1` (`total`), and the
count of points that lie a fixed step `(P, R)` apart on a line (`step_count`): at most one in `P + R` sizes in a row.  `inv_mix` is the
inequality between inverses that bounds the sum of `1 / (P + R)` over all sequences of moves.

Used by `TM.SubTripleCount` and by `lean/Rare.lean` of 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA; the method is that of
`lean/Rare.lean` of 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE.
-/

namespace PairCount

open TM.FairShare

/-- At most one term counts. -/
theorem S_le_one {g : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ 1) → (∀ s t, s < n → t < n → 0 < g s → 0 < g t → s = t) → S n g ≤ 1
  | 0, _, _ => by simp [S]
  | n + 1, h₁, h₂ => by
    rw [S]
    have := h₁ n (by omega)
    by_cases hn : g n = 0
    · have := S_le_one (n := n) (fun t ht => h₁ t (by omega)) (fun s t hs ht => h₂ s t (by omega) (by omega)); omega
    · have : S n g = 0 := by
        apply Classical.byContradiction; intro h
        obtain ⟨t, ht, hg⟩ := TM.FairShare.S_pos (Nat.pos_of_ne_zero h)
        have := h₂ t n (by omega) (by omega) hg (by omega); omega
      omega

/-- Terms that count are `q` apart. -/
theorem S_spaced (q : Nat) (hq : 0 < q) {g : Nat → Nat} (h₁ : ∀ t, g t ≤ 1)
    (h₂ : ∀ s t, 0 < g s → 0 < g t → s % q = t % q) (M : Nat) : S M g * q ≤ M + q := by
  induction M using Nat.strongRecOn with
  | _ M ih =>
  by_cases hM : M ≤ q
  · have : S M g ≤ 1 := S_le_one (fun t _ => h₁ t) fun s t hs ht gs gt => by
      have := h₂ s t gs gt
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have := Nat.mul_le_mul_right q this; omega
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + q := ⟨M - q, by omega⟩
    have i := ih m (by omega)
    have : S q (fun t => g (m + t)) ≤ 1 := S_le_one (fun t _ => h₁ _) fun s t hs ht gs gt => by
      have h := h₂ _ _ gs gt
      have e : ∀ s t, s ≤ t → t < q → (m + s) % q = (m + t) % q → s = t := by
        intro s t hst ht h
        have h' := Nat.sub_mod_eq_zero_of_mod_eq h.symm
        rw [show m + t - (m + s) = t - s by omega, Nat.mod_eq_of_lt (by omega)] at h'; omega
      rcases Nat.le_total s t with h' | h'
      · exact e s t h' ht h
      · exact (e t s h' hs h.symm).symm
    rw [S_append, Nat.add_mul]
    have := Nat.mul_le_mul_right q this; omega

/-- `g` summed over the pairs of size `s`. -/
def row (g : Nat → Nat → Nat) (s : Nat) : Nat := S (s + 1) fun p => g p (s - p)

/-- `g` summed over the pairs of sizes `N, ..., N + M - 1`. -/
def total (g : Nat → Nat → Nat) (N M : Nat) : Nat := S M fun i => row g (N + i)

/-- `g` counts points `(a, b)` that lie multiples of `(P, R)` apart. -/
structure Step (P R : Nat) (g : Nat → Nat → Nat) : Prop where
  pos : 0 < P
  le : ∀ a b, g a b ≤ 1
  on : ∀ a b a' b', 0 < g a b → 0 < g a' b' → ∃ j : Int, (a : Int) - a' = j * P ∧ (b : Int) - b' = j * R

theorem step_count {P R : Nat} {g : Nat → Nat → Nat} (L : Step P R g) (N M : Nat) : total g N M * (P + R) ≤ M + (P + R) := by
  have hP := L.pos
  refine S_spaced (P + R) (by omega) (fun i => ?_) (fun i j gi gj => ?_) M
  · refine S_le_one (fun p _ => L.le _ _) fun p p' hp hp' h₁ h₂ => ?_
    obtain ⟨j, e₁, e₂⟩ := L.on _ _ _ _ h₁ h₂
    have : j * ((P + R : Nat) : Int) = 0 := by push_cast; rw [Int.mul_add]; omega
    rcases Int.mul_eq_zero.1 this with h | h
    · subst h; omega
    · omega
  · obtain ⟨p, hp, h₁⟩ := S_pos gi
    obtain ⟨p', hp', h₂⟩ := S_pos gj
    obtain ⟨t, e₁, e₂⟩ := L.on _ _ _ _ h₁ h₂
    have e : ((i : Int) - j) = ((P + R : Nat) : Int) * t := by
      rw [Int.mul_comm]; push_cast; rw [Int.mul_add]; omega
    have h₃ : (i : Int) % ((P + R : Nat) : Int) = (j : Int) % ((P + R : Nat) : Int) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ⟨t, e⟩)
    exact_mod_cast h₃

/-- The same as a bound on the count. -/
theorem step_count_rat {P R : Nat} {g : Nat → Nat → Nat} (L : Step P R g) (N M : Nat) :
    ((total g N M : Nat) : Rat) ≤ M * ((P : Rat) + R)⁻¹ + 1 := by
  have hP := L.pos
  have l : ((total g N M : Nat) : Rat) * (P + R) ≤ M + (P + R) := by exact_mod_cast step_count L N M
  have pa : (0 : Rat) < (P : Rat) + R := by exact_mod_cast (by omega : 0 < P + R)
  have pz : 0 < ((P : Rat) + R)⁻¹ := Rat.inv_pos.2 pa
  have hz : ((P : Rat) + R) * ((P : Rat) + R)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have l' := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pz)
  have e₁ : ((total g N M : Nat) : Rat) * (P + R) * ((P : Rat) + R)⁻¹ = (total g N M : Nat) * (((P : Rat) + R) * ((P : Rat) + R)⁻¹) :=
    Rat.mul_assoc _ _ _
  have e₂ : ((M : Rat) + (P + R)) * ((P : Rat) + R)⁻¹ = M * ((P : Rat) + R)⁻¹ + (P + R) * ((P : Rat) + R)⁻¹ := Rat.add_mul _ _ _
  rw [e₁, e₂, hz] at l'; grind

theorem row_add (g h : Nat → Nat → Nat) (s : Nat) : row (fun p r => g p r + h p r) s = row g s + row h s := S_plus _ _ _

theorem total_add (g h : Nat → Nat → Nat) (N M : Nat) : total (fun p r => g p r + h p r) N M = total g N M + total h N M := by
  unfold total; rw [← S_plus]; exact S_congr (fun i => row_add g h _) M

/-! ## Inverses -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

theorem inv_mix (x y c : Rat) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    (1 + c) * (1 + c) * (x + c * y)⁻¹ ≤ x⁻¹ + c * y⁻¹ := by
  have hz : 0 < x + c * y := by have := Rat.mul_pos hc hy; grind
  have h₁ : x * x⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h₂ : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h₃ : (x + c * y) * (x + c * y)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have p := Rat.mul_pos hc (Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.2 hx) (Rat.inv_pos.2 hy)) (Rat.inv_pos.2 hz))
  have q := Rat.mul_nonneg (sq_nonneg (x - y)) (Rat.le_of_lt p)
  generalize (x + c * y)⁻¹ = w at *
  generalize x⁻¹ = u at *
  generalize y⁻¹ = v at *
  have e : u + c * v - (1 + c) * (1 + c) * w = (x - y) * (x - y) * (c * (u * v * w)) := by grind
  grind

theorem inv_scale (c x : Rat) : (c * x)⁻¹ = c⁻¹ * x⁻¹ := by rw [Rat.inv_mul_rev, Rat.mul_comm]

theorem inv_mono {x y : Rat} (hx : 0 < x) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have h₁ : x * x⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h₂ : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have p₁ := Rat.mul_pos (Rat.inv_pos.2 hx) (Rat.inv_pos.2 (show 0 < y by grind))
  have q := Rat.mul_nonneg (show 0 ≤ y - x by grind) (Rat.le_of_lt p₁)
  generalize x⁻¹ = u at *
  generalize y⁻¹ = v at *
  have : (y - x) * (u * v) = u - v := by grind
  grind

theorem S_le {g h : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ h t) → S n g ≤ S n h
  | 0, _ => Nat.le_refl _
  | n + 1, e => Nat.add_le_add (S_le fun t ht => e t (by omega)) (e n (by omega))

theorem total_le {g h : Nat → Nat → Nat} (e : ∀ a b, g a b ≤ h a b) (N M : Nat) : total g N M ≤ total h N M :=
  S_le fun _ _ => S_le fun _ _ => e _ _

end PairCount

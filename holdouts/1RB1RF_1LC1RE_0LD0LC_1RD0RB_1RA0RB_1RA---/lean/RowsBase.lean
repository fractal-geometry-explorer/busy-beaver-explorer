import PowTac
set_option linter.unusedSimpArgs false

namespace H65140
open TM

/-- Residue as a number: none is 2. -/
def mc : Option Nat → Nat
  | none => 2
  | some r => r

@[simp] theorem mc_none : mc none = 2 := rfl
@[simp] theorem mc_some (r : Nat) : mc (some r) = r := rfl

theorem mc_mres_cons (g : Nat) (G : List Nat) : mc (mres (g :: G)) = if g % 3 = 2 then mc (mres G) else g % 3 := by
  simp only [mres]; split <;> rfl
theorem mc_mres2_cons (g : Nat) (G : List Nat) : mc (mres2 (g :: G)) = if g % 3 = 2 then mc (mres2 G) else mc (mres G) := by
  simp only [mres2]; split <;> rfl
theorem mc_mres_nil : mc (mres []) = 2 := rfl
theorem mc_mres2_nil : mc (mres2 []) = 2 := rfl

theorem r2_kn0 (n : Nat) (X : List Nat) : kn0 (List.replicate n 2 ++ X) = n + kn0 X := (rep2_n n X).1
theorem r2_kn20 (n : Nat) (X : List Nat) : kn20 (List.replicate n 2 ++ X) = n + kn20 X := (rep2_n n X).2.1
theorem r2_mres (n : Nat) (X : List Nat) : mres (List.replicate n 2 ++ X) = mres X := (rep2_n n X).2.2.1
theorem r2_mres2 (n : Nat) (X : List Nat) : mres2 (List.replicate n 2 ++ X) = mres2 X := (rep2_n n X).2.2.2.1
theorem r5_kn0 (n : Nat) (X : List Nat) : kn0 (List.replicate n 5 ++ X) = 2 * n + kn0 X := (rep5_n n X).1
theorem r5_kn20 (n : Nat) (X : List Nat) : kn20 (List.replicate n 5 ++ X) = 2 * n + kn20 X := (rep5_n n X).2.1
theorem r5_mres (n : Nat) (X : List Nat) : mres (List.replicate n 5 ++ X) = mres X := (rep5_n n X).2.2.1
theorem r5_mres2 (n : Nat) (X : List Nat) : mres2 (List.replicate n 5 ++ X) = mres2 X := (rep5_n n X).2.2.2.1

theorem mfacts (X : List Nat) :
    ((mc (mres X) = 2 ∧ nmis X = 0) ∨ (mc (mres X) ≤ 1 ∧ 1 ≤ nmis X)) ∧
    ((mc (mres2 X) = 2 ∧ nmis X ≤ 1) ∨ (mc (mres2 X) ≤ 1 ∧ 2 ≤ nmis X)) ∧
    kn0 X ≤ kn20 X ∧ kn20 X ≤ psum X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases e : mres X with
    | none => left; exact ⟨rfl, (mres_none X).1 e⟩
    | some r =>
      right; refine ⟨mres_lt e, ?_⟩
      have : nmis X ≠ 0 := fun h => by rw [(mres_none X).2 h] at e; cases e
      omega
  · cases e : mres2 X with
    | none =>
      left; refine ⟨rfl, ?_⟩
      rcases Nat.lt_or_ge (nmis X) 2 with h | h
      · omega
      · exact absurd e (nmis_two h)
    | some r =>
      right; refine ⟨mres2_lt e, ?_⟩
      rcases Nat.lt_or_ge (nmis X) 2 with h | h
      · rw [mres2_none (by omega)] at e; cases e
      · exact h
  · have := knext2_ge X 0; simp only [kn0, kn20]; omega
  · have := knext2_le X 0; simp only [kn20]; omega


theorem vh_r2 (n a : Nat) (X : List Nat) (ha : 1 ≤ a) :
    vh a (List.replicate n 2 ++ X) = 2 ^ (a - 1 + n) - 2 ^ (a - 1) + vh (a + n) X := by
  have := vh_rep2 n a X ha
  have := pow_le (show a - 1 ≤ a - 1 + n by omega)
  omega

theorem r2n (n : Nat) : List.replicate n 2 = List.replicate n 2 ++ [] := by simp
theorem r5n (n : Nat) : List.replicate n 5 = List.replicate n 5 ++ [] := by simp
theorem r2_mres' (n : Nat) : mres (List.replicate n 2) = none := by rw [r2n, r2_mres]; rfl
theorem r2_mres2' (n : Nat) : mres2 (List.replicate n 2) = none := by rw [r2n, r2_mres2]; rfl
theorem r5_mres' (n : Nat) : mres (List.replicate n 5) = none := by rw [r5n, r5_mres]; rfl
theorem r5_mres2' (n : Nat) : mres2 (List.replicate n 5) = none := by rw [r5n, r5_mres2]; rfl
theorem r2_kn0' (n : Nat) : kn0 (List.replicate n 2) = n := by rw [r2n, r2_kn0]; rfl
theorem r2_kn20' (n : Nat) : kn20 (List.replicate n 2) = n := by rw [r2n, r2_kn20]; rfl
theorem r5_kn0' (n : Nat) : kn0 (List.replicate n 5) = 2 * n := by rw [r5n, r5_kn0]; rfl
theorem r5_kn20' (n : Nat) : kn20 (List.replicate n 5) = 2 * n := by rw [r5n, r5_kn20]; rfl
theorem vh_r2' (n a : Nat) (ha : 1 ≤ a) :
    vh a (List.replicate n 2) = 2 ^ (a - 1 + n) - 2 ^ (a - 1) + 2 ^ (a + n - 1) := by
  rw [r2n, vh_r2 n a [] ha]; rfl
theorem vh_r5 : ∀ (n a : Nat) (X : List Nat), 1 ≤ a →
    3 * vh a (List.replicate n 5 ++ X) + 2 ^ (a - 1) = 2 ^ (a - 1 + 2 * n) + 3 * vh (a + 2 * n) X
  | 0, a, X, _ => by simp; omega
  | n + 1, a, X, ha => by
    rw [List.replicate_succ, List.cons_append]
    have ih := vh_r5 n (a + 2) X (by omega)
    simp only [vh, show (5 + 2) / 3 = 2 from rfl]
    have e1 : a + 2 - 1 = a - 1 + 2 := by omega
    have e2 : a + 2 + 2 * n = a + 2 * (n + 1) := by omega
    have e3 : a - 1 + 2 + 2 * n = a - 1 + 2 * (n + 1) := by omega
    rw [e1, e2, e3] at ih
    have p1 : 2 ^ (a - 1 + 2) = 4 * 2 ^ (a - 1) := by rw [Nat.pow_add]; omega
    omega
theorem vh_r5' (n a : Nat) (ha : 1 ≤ a) :
    3 * vh a (List.replicate n 5) + 2 ^ (a - 1) = 2 ^ (a - 1 + 2 * n) + 3 * 2 ^ (a + 2 * n - 1) := by
  have := vh_r5 n a [] ha; simp at this; simpa [vh] using this

end H65140

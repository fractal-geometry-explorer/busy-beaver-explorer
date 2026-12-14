import WalkClosed

/-! # Kit for the converse: some step applies at every corresponding state where the walk goes on -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

theorem lead_split (b : Bool) : ∀ X : List Bool, ∃ t Xr, X = rf t b ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = (!b) :: Z)
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | x :: xs => by
    by_cases hx : x = b
    · obtain ⟨t, Xr, h1, h2⟩ := lead_split b xs
      exact ⟨t + 1, Xr, by rw [hx, h1, List.replicate_succ, List.cons_append], h2⟩
    · refine ⟨0, x :: xs, rfl, Or.inr ⟨xs, ?_⟩⟩
      cases x <;> cases b <;> simp_all

theorem lead_rf (b : Bool) (c : Bool) (Z : List Bool) (hc : c ≠ b) : ∀ m : Nat, lead b (rf m b ++ c :: Z) = (m, c :: Z)
  | 0 => by simp [lead, hc]
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [lead, ite_true, lead_rf b c Z hc m]

theorem stripL_app : ∀ (L Y : List Bool), stripL L (L ++ Y) = some Y
  | [], Y => rfl
  | a :: L, Y => by simp only [List.cons_append, stripL, ite_true, stripL_app L Y]

theorem matchRun_pat (b : Bool) (a : Nat) (c : Bool) (L Y : List Bool) (r : Nat) (hc : c ≠ b) :
    matchRun b a (c :: L) (rf (2 * r + a) b ++ (c :: L ++ Y)) = some (r, Y) := by
  unfold matchRun
  rw [List.cons_append, lead_rf b c _ hc]
  simp only
  rw [if_pos ⟨by omega, by omega⟩, ← List.cons_append, stripL_app, show (2 * r + a - a) / 2 = r by omega]

theorem matchC_pat (s : Nat) (Z : List Bool) : matchC (rf (s + 1) true ++ ([false] ++ Z)) = some (s, Z) := by
  unfold matchC
  rw [show [false] ++ Z = false :: Z from rfl, lead_rf true false Z (by decide)]

theorem walkAux_ge : ∀ (l : List (Bool × Bool)) (S : Mode) (flag borrow : Bool) (k p d i : Nat) (c : Bool) (δ : Nat),
    walkAux l S flag borrow k p d = some (i, c, δ) → p + k + 1 ≤ i
  | [], _, _, _, _, _, _, _, _, _, h => by simp [walkAux] at h
  | x :: rest, S, flag, borrow, k, p, d, i, c, δ, h => by
    unfold walkAux at h
    simp only at h
    split at h
    · have := walkAux_ge rest _ _ _ _ _ _ _ _ _ h; omega
    · cases S with
      | O =>
        simp only at h
        split at h
        · split at h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
        · have := walkAux_ge rest _ _ _ _ _ _ _ _ _ h; omega
      | Q =>
        simp only at h
        have := walkAux_ge rest _ _ _ _ _ _ _ _ _ h; omega

theorem stepW_some (f : List Bool → Bool → List Bool → Nat → Nat → Option Out) (hf : f ∈ fams)
    (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (H : f S h X lv vv ≠ none) :
    stepW S h X lv vv ≠ none := by
  unfold stepW
  intro hn
  rw [List.findSome?_eq_none_iff] at hn
  exact H (hn f hf)

theorem inc_allzero : ∀ (t : Nat) (R : List Bool), inc R = rf t false → R = rf t true
  | 0, R, h => by cases R with
    | nil => rfl
    | cons x R => cases x <;> simp [inc] at h
  | t + 1, R, h => by
    cases R with
    | nil => simp [inc] at h
    | cons x R =>
      cases x
      · simp [inc, List.replicate_succ] at h
      · simp only [inc, List.replicate_succ, List.cons.injEq, true_and] at h ⊢
        exact inc_allzero t R h

theorem pairsOf_rf0 (b : Bool) (r : Nat) : pairsOf (rf (2 * r) b) = rf r (b, b) := by
  have := pairsOf_rf b [] r
  simpa [pairsOf] using this

end H49767

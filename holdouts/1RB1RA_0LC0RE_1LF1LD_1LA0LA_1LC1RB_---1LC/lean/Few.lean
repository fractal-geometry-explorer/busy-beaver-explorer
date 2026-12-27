import Doubling
import TM.History

/-!
# Few visits lead to a halt

The doubling map `op` of `Doubling.lean`, started from the visit `S(0, 4, u - 1)`, that is from `(0, u, u + 3)`, for any `u ≥ 1`.
The blank tape gives `u = 2`, and every reset gives such a start with some more pairs on the left.

Take two starts `u < u'` whose runs make the same kinds of operations (`kind`: doubling, exact hit, carry, reset).  Then the first run always
has the smaller `u`, at least as large a gap `v - u` and at least as large a left block (`Ord`).  A halt needs `u = v - u`, which then cannot
hold in both runs (`ord_step`).

`few`: of all `u`, fewer than `5^(R + 1)` halt within `R + 1` operations.  `halts_from_iff`: this is halting of the machine itself.
-/

set_option autoImplicit false

namespace H50923.Few

open TM TM.History

/-- The first state below the second. -/
def Ord (x y : Nat × Nat × Nat) : Prop := y.1 ≤ x.1 ∧ x.2.1 < y.2.1 ∧ y.2.2 + x.2.1 ≤ x.2.2 + y.2.1

/-- Which operation comes next. -/
def kind (x : Nat × Nat × Nat) : Nat :=
  if 2 * x.2.1 < x.2.2 then 0 else if x.1 = 0 then 1 else if 2 * x.2.1 = x.2.2 then 2 else 3

theorem kind_lt (x : Nat × Nat × Nat) : kind x < 4 := by
  unfold kind; repeat' split
  all_goals omega

theorem ord_irr {x : Nat × Nat × Nat} : ¬ Ord x x := by
  intro h; exact Nat.lt_irrefl _ h.2.1

/-- **One operation keeps the order, and not both runs halt.** -/
theorem ord_step {x y : Nat × Nat × Nat} (o : Ord x y) (hk : kind x = kind y) :
    (op x = none → op y = none → False) ∧ ∀ x' y', op x = some x' → op y = some y' → Ord x' y' := by
  obtain ⟨c, u, v⟩ := x
  obtain ⟨c', u', v'⟩ := y
  simp only [Ord] at o
  simp only [kind] at hk
  by_cases h : 2 * u < v
  · have h' : 2 * u' < v' := by
      rw [ite_eq_left h] at hk
      repeat' split at hk
      all_goals omega
    rw [op_lt _ _ _ h, op_lt _ _ _ h']
    refine ⟨fun e => (by cases e), fun a b e e' => ?_⟩
    cases e; cases e'; simp only [Ord]; omega
  have h' : ¬ 2 * u' < v' := by
    rw [ite_eq_right h] at hk
    repeat' split at hk
    all_goals omega
  rw [ite_eq_right h, ite_eq_right h'] at hk
  by_cases z : c = 0
  · obtain rfl : c' = 0 := by omega
    subst z
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 h) with g | g
    · rw [op_reset _ _ g]
      refine ⟨fun e => (by cases e), fun a b e e' => ?_⟩
      have g' : v' < 2 * u' := by
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 h') with g' | g'
        · exact g'
        · rw [op_halt _ _ g'.symm] at e'; cases e'
      rw [op_reset _ _ g'] at e'
      cases e; cases e'; simp only [Ord]; omega
    · rw [op_halt _ _ g.symm, op_reset u' v' (by omega)]
      exact ⟨fun _ e => by (cases e), fun a b e => by cases e⟩
  · have z' : c' ≠ 0 := by
      rw [ite_eq_right z] at hk
      repeat' split at hk
      all_goals omega
    rw [ite_eq_right z, ite_eq_right z'] at hk
    obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ d, c' = d + 1 := ⟨c' - 1, by omega⟩
    have g : v < 2 * u ∧ v' < 2 * u' := by
      repeat' split at hk
      all_goals omega
    rw [op_carry _ _ _ g.1, op_carry _ _ _ g.2]
    refine ⟨fun e => (by cases e), fun a b e e' => ?_⟩
    cases e; cases e'; simp only [Ord]; omega

/-- **Few starts halt.**  Of all `u`, fewer than `5^(R + 1)` halt from `(0, u, u + 3)` within `R + 1` operations. -/
theorem few (R : Nat) : ∃ L : List Nat, L.length < 5 ^ (R + 1) ∧ ∀ u, Ends op R (0, u, u + 3) → u ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := op) Ord ord_irr kind_lt ord_step R (fun x => ∃ u, x = (0, u, u + 3)) (by
    rintro x y ⟨u, rfl⟩ ⟨w, rfl⟩
    simp only [Ord]
    rcases Nat.lt_trichotomy u w with h | h | h
    · exact .inr (.inl (by omega))
    · exact .inl (by rw [h])
    · exact .inr (.inr (by omega)))
  refine ⟨L.map (·.2.1), by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun u h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨u, rfl⟩, h⟩, rfl⟩

theorem ends_of : ∀ (n : Nat) (s : Nat × Nat × Nat), opIter n s = none → ∃ R, Ends op R s
  | 0, s, h => by cases h
  | n + 1, s, h => by
    cases e : op s with
    | none => exact ⟨0, e⟩
    | some t =>
      rw [opIter, e] at h
      obtain ⟨R, r⟩ := ends_of n t h
      exact ⟨R + 1, .inr ⟨t, e, r⟩⟩

theorem of_ends : ∀ (R : Nat) (s : Nat × Nat × Nat), Ends op R s → ∃ n, opIter n s = none
  | 0, s, h => ⟨1, by rw [opIter_one]; exact h⟩
  | R + 1, s, h => by
    rcases h with h | ⟨t, e, r⟩
    · exact ⟨1, by rw [opIter_one]; exact h⟩
    · obtain ⟨n, h⟩ := of_ends R t r
      exact ⟨n + 1, by rw [opIter, e]; exact h⟩

/-- **The same for the machine.**  It halts from the visit `S(0, 4, b)` iff `u = b + 1` halts within some number of operations.
From blank tape it reaches `S(0, 4, 1)`, `u = 2` (`blank_to_S`). -/
theorem halts_from_iff (b : Nat) : Halts trans (S 0 1 b) ↔ ∃ R, Ends op R (0, b + 1, b + 1 + 3) := by
  have e : phi (0, 1, b) = (0, b + 1, b + 1 + 3) := by simp only [phi]; rw [show 1 + b + 3 = b + 1 + 3 by omega]
  rw [show S 0 1 b = S (0, 1, b).1 (0, 1, b).2.1 (0, 1, b).2.2 from rfl, halts_from, orbit_op, e]
  exact ⟨fun ⟨n, h⟩ => ends_of n _ h, fun ⟨R, h⟩ => of_ends R _ h⟩

#print axioms few
#print axioms halts_from_iff

end H50923.Few

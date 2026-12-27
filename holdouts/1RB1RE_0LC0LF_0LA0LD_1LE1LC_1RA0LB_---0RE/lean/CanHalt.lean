import Contact

/-! # The pattern alone does not keep the machine running

`pattern_halts`: a stage with the pattern of `Contact.lean` and the shape seen in the runs of both holdouts, from which the machine halts after 463 rules,
whatever stands further back in the second list.  So a proof that the two holdouts never halt has to use more than the pattern. -/

namespace H40254

open TM

/-- `W` behind the second list. -/
def Sk.app (W : List Nat) : Sk → Sk
  | .B S V => .B S (V ++ W)
  | .C S V => .C S (V ++ W)

/-- The rule does not come to the end of the second list. -/
def Sk.inside : Sk → Bool
  | .B _ V => !V.isEmpty
  | .C _ _ => true

theorem rule_app (W : List Nat) {s : Sk} (h : s.inside = true) : rule (s.app W) = (rule s).map (Sk.app W) := by
  cases s with
  | B S V =>
    cases V with
    | nil => cases h
    | cons k V => cases k <;> cases hS : hd S <;> simp [Sk.app, rule, hd, show S.head?.getD 0 = _ from by simpa [hd] using hS]
  | C S V =>
    simp only [Sk.app, rule]
    split <;> split <;> rfl

/-- The rules run out within `n` rules, inside the second list. -/
def out : Nat → Sk → Bool
  | 0, _ => false
  | n + 1, s => s.inside && match rule s with
    | none => true
    | some s' => out n s'

theorem out_halts (W : List Nat) {n : Nat} {s : Sk} (h : out n s = true) : Halts trans (s.app W).cfg := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    simp only [out, Bool.and_eq_true] at h
    have h1 := rule_app W h.1
    cases hr : rule s with
    | none => rw [hr] at h1; exact rule_none h1
    | some s' =>
      rw [hr] at h1
      obtain ⟨t, _, _, ht⟩ := rule_some (s' := s'.app W) h1
      exact (halts_iff_of_steps' trans ht).mpr (ih (by simpa [hr] using h.2))

/-- First list `38, 1^8, 16, 1^4, 3`; second list `(0, 1)^4, 0, 3, (0, 1)^3, 0, 4, (0, 1)^3, 0` and anything behind it. -/
def shape (W : List Nat) : Sk :=
  .B (38 :: rp 8 [1] (16 :: rp 4 [1] [3])) ((rp 4 [0, 1] (0 :: 3 :: rp 3 [0, 1] (0 :: 4 :: rp 3 [0, 1] [0]))) ++ W)

/-- **It has the pattern and halts, for every `W`.** -/
theorem pattern_halts (W : List Nat) : Inv (shape W) ∧ Halts trans (shape W).cfg := by
  constructor
  · refine ⟨by decide, Or.inl ?_⟩
    show Top 38 (rp 8 [1] (16 :: rp 4 [1] [3])) (hd (0 :: _) = 0)
    unfold Top
    rw [ite_eq_right (by decide)]
    exact ⟨lowR_sound (S := [(1, 8), (16, 1), (1, 4), (3, 1)]) (by decide), Or.inl (by decide)⟩
  · exact out_halts W (n := 464) (s := .B (38 :: rp 8 [1] (16 :: rp 4 [1] [3])) (rp 4 [0, 1] (0 :: 3 :: rp 3 [0, 1] (0 :: 4 :: rp 3 [0, 1] [0])))) (by decide +kernel)

#print axioms pattern_halts

end H40254

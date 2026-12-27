import RoundsTM
import TM.History

/-!
# Few starts of the round map halt

The round map `rnext x c` (RoundsTM.lean) from any `x` and a fixed `c`; the run from blank tape has `(4, 11)`.

Take two starts `x < x'` whose runs make the same kinds of rounds (`kind`).  The first run always has the smaller `x` and at least as large a `c`
(`Ord`).  A halt needs `2 x - c = 1` or `2`, and this difference is always smaller in the first run, so the two runs cannot both halt in the same
way (`ord_step`).

`few`: for every `c`, of all `x`, fewer than `4^(R + 1)` halt within `R + 1` rounds.  `halts` and `runs` say what this means for the machine.
-/

set_option autoImplicit false

namespace H12891.Few

open TM.History

def turn (p : Nat × Nat) : Option (Nat × Nat) := rnext p.1 p.2

/-- The first state below the second. -/
def Ord (p q : Nat × Nat) : Prop := p.1 < q.1 ∧ q.2 ≤ p.2

/-- The kind of a round: up (0), down with even or odd `c` (1, 2).  A halt has the label of a kind that cannot be confused with it. -/
def kind (p : Nat × Nat) : Nat := if 2 * p.1 ≤ p.2 + 1 then 0 else 1 + p.2 % 2

theorem kind_lt (p : Nat × Nat) : kind p < 3 := by unfold kind; split <;> omega

theorem ord_irr {p : Nat × Nat} : ¬ Ord p p := fun h => Nat.lt_irrefl _ h.1

/-- **One round keeps the order, and not both runs halt.** -/
theorem ord_step {p q : Nat × Nat} (o : Ord p q) (hk : kind p = kind q) :
    (turn p = none → turn q = none → False) ∧ ∀ p' q', turn p = some p' → turn q = some q' → Ord p' q' := by
  obtain ⟨x, c⟩ := p
  obtain ⟨x', c'⟩ := q
  simp only [Ord] at o
  simp only [kind] at hk
  have g : (2 * x ≤ c + 1 ∧ 2 * x' ≤ c' + 1) ∨ (c + 1 < 2 * x ∧ c' + 1 < 2 * x' ∧ c % 2 = c' % 2) := by
    repeat' split at hk
    all_goals omega
  simp only [turn, rnext]
  constructor
  · intro h h'
    repeat' split at h
    all_goals repeat' split at h'
    all_goals first | omega | (cases h; done) | (cases h'; done)
  · intro p' q' h h'
    repeat' split at h
    all_goals repeat' split at h'
    all_goals first | (exfalso; omega) | (cases h; done) | (cases h'; done) | (cases h; cases h'; simp only [Ord]; omega)

/-- **Few starts halt.**  For every `c`: of all `x`, fewer than `4^(R + 1)` halt from `(x, c)` within `R + 1` rounds. -/
theorem few (c R : Nat) : ∃ L : List Nat, L.length < 4 ^ (R + 1) ∧ ∀ x, Ends turn R (x, c) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun p => ∃ x, p = (x, c)) (by
    rintro p q ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [Ord]
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact .inr (.inl ⟨h, Nat.le_refl _⟩)
    · exact .inl (by rw [h])
    · exact .inr (.inr ⟨h, Nat.le_refl _⟩))
  refine ⟨L.map (·.1), by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun x h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨x, rfl⟩, h⟩, rfl⟩

/-- A start that ends halts on the machine. -/
theorem halts : ∀ (R : Nat) (p : Nat × Nat), 15 ≤ p.1 + p.2 → Ends turn R p → HaltsAt (Pc p.1 0 p.2)
  | 0, p, hs, h => by have := round_sound p.1 p.2 hs; rwa [show rnext p.1 p.2 = none from h] at this
  | R + 1, p, hs, h => by
    have s := round_sound p.1 p.2 hs
    rcases h with h | ⟨q, e, h⟩
    · rwa [show rnext p.1 p.2 = none from h] at s
    · have e : rnext p.1 p.2 = some q := e
      rw [e] at s
      exact HaltsAt.pre s.star (halts R q (by have := rnext_grow _ _ _ e; omega) h)

/-- **From every other start the machine runs on.** -/
theorem runs : ∀ (R : Nat) (p : Nat × Nat), 15 ≤ p.1 + p.2 → ¬ Ends turn R p → ∃ n c, R ≤ n ∧ steps n (Pc p.1 0 p.2) = some c
  | 0, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | R + 1, p, hs, h => by
    cases e : turn p with
    | none => exact absurd (.inl e) h
    | some q =>
      have e' : rnext p.1 p.2 = some q := e
      have s := round_sound p.1 p.2 hs
      rw [e'] at s
      obtain ⟨n, s⟩ := s
      obtain ⟨m, c, l, s'⟩ := runs R q (by have := rnext_grow _ _ _ e'; omega) fun h' => h (.inr ⟨q, e, h'⟩)
      exact ⟨n + 1 + m, c, by omega, TM.steps_seq H12891.trans s s'⟩

#print axioms few
#print axioms halts
#print axioms runs

end H12891.Few

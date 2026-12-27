import Visit
import TM.PassWord

/-!
# Long runs of 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---: the rules of visits with step counts

The rules of `Visit.lean` again, each with a lower bound for its steps, so that `TM.PassWord.rounds` can follow the run and
bound its length.  Main theorem: `far_sound`.
-/

namespace H112145

open TM TM.PassWord

/-- One visit turns the stream `s` into `s'` in at least `c` steps. -/
def VisC (c : Nat) (s s' : Tape) : Prop :=
  ∀ (x : Bool) (L : Tape), ∃ n, c ≤ n ∧ steps n ⟨cons false (cons x L), s, .C⟩ = some ⟨L, cons x (cons false s'), .A⟩

/-- What a visit makes of `1 0 1 1`. -/
def junk : List Bool := [false, false, false, true]

theorem law : Law VisC junk where
  zero s x L := ⟨2, by omega, rfl⟩
  one a c s s' h x L := by
    obtain ⟨n, hn, e⟩ := h true (cons true (cons false (cons x L)))
    cases a
    · exact ⟨5 + n + 3, by omega, steps_seq trans (steps_seq trans (by rfl) e) (by rfl)⟩
    · exact ⟨5 + n + 3, by omega, steps_seq trans (steps_seq trans (by rfl) e) (by rfl)⟩
  two a b s s₁ s' h₁ h₂ x L := by
    obtain ⟨n₁, hn₁, e₁⟩ := h₁ false (cons false (cons true (cons false (cons x L))))
    obtain ⟨n₂, hn₂, e₂⟩ := h₂ true (cons false (cons true (cons false (cons x L))))
    have a₁ : steps 2 ⟨cons false (cons true (cons false (cons x L))), cons false (cons false s₁), .A⟩ =
        some ⟨cons false (cons true (cons false (cons true (cons false (cons x L))))), s₁, .C⟩ := rfl
    exact ⟨4 + n₁ + 2 + n₂ + 8, by omega,
      steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (by rfl) e₁) a₁) e₂) (by rfl)⟩
  junk s x L := ⟨12, by omega, rfl⟩

theorem round_steps (c : Nat) (s s' : Tape) (h : VisC c (cons true (cons false s)) s') :
    ∃ n, c ≤ n ∧ steps n (LE s) = some (LE s') := by
  obtain ⟨n, hn, e⟩ := h true blank
  have a : steps 6 ⟨cons false (cons false blank), cons true (cons false s), .A⟩ =
      some ⟨cons false (cons true blank), cons true (cons false s), .C⟩ := rfl
  rw [blank_eq] at a
  exact ⟨6 + n, by omega, steps_seq trans a e⟩

/-- `k` rounds from blank tape, and the largest number of visits seen is `2^M`. -/
def farOK (k M : Nat) : Bool :=
  match rounds junk 1000000000 k [true] 0 with
  | some (_, M') => decide (M' ≠ 0 ∧ M ≤ M')
  | none => false

theorem far_sound {k M : Nat} (h : farOK k M = true) : ∃ n c, 2 ^ M ≤ n ∧ steps n init = some c := by
  unfold farOK at h
  split at h
  · next v M' e =>
    obtain ⟨h0, h1⟩ := of_decide_eq_true h
    obtain ⟨n, e1, h2⟩ := rounds_sound trans law LE round_steps _ _ _ _ _ _ e
    have := Nat.pow_le_pow_right (n := 2) (by omega) h1
    exact ⟨4 + n, _, by omega, steps_seq trans start e1⟩
  · cases h

end H112145

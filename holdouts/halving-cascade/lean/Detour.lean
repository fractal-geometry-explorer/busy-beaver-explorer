import WallNine

/-!
# The ninth machine without its detour

`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` turns at a wall into state C instead of E.  On a 1 the two states do the same.  On a 0 the head goes one cell
to the right and back, two steps, and then stands there in state E.  `H28668s` is the table that turns into E at once: it makes no more steps, and
its table is an ordinary one with the core of `Core.lean`.
-/

namespace Detour

open TM Core Nine Walls

/-- The table without the detour. -/
def H28668s : St → Bool → Option (Bool × Dir × St)
  | .F, true => some (false, .L, .E)
  | s, x => H28668 s x

/-- The two machines stand on the same tape, in the same state or at the start of the detour. -/
def Same (c' c : Cfg St) : Prop :=
  c' = c ∨ (c'.st = .E ∧ c = ⟨c'.l, c'.r, .C⟩ ∧ c'.r 1 = false)

theorem cells (r : Tape) (h₀ : r 0 = false) (h₁ : r 1 = false) : cons false (cons false (tail (tail r))) = r := by
  funext n
  match n with
  | 0 => exact h₀.symm
  | 1 => exact h₁.symm
  | n + 2 => rfl

theorem follow {c' c d' : Cfg St} (h : Same c' c) (e : step H28668s c' = some d') :
    ∃ k d, 1 ≤ k ∧ steps H28668 k c = some d ∧ Same d' d := by
  rcases h with rfl | ⟨hs, rfl, h₁⟩
  · obtain ⟨l, r, s⟩ := c'
    by_cases hF : s = .F ∧ r 0 = true
    · obtain ⟨rfl, h₀⟩ := hF
      simp only [step, H28668s, h₀, Option.some.injEq] at e
      subst e
      exact ⟨1, _, Nat.le_refl _, by simp only [steps, step, H28668, h₀], .inr ⟨rfl, rfl, rfl⟩⟩
    · have : H28668s s (r 0) = H28668 s (r 0) := by
        cases s <;> cases h₀ : r 0 <;> simp_all [H28668s]
      refine ⟨1, d', Nat.le_refl _, ?_, .inl rfl⟩
      simp only [step, this] at e
      simp only [steps, step, e]
  · obtain ⟨l, r, s⟩ := c'
    simp only at hs h₁
    subst hs
    cases h₀ : r 0
    · refine ⟨3, d', by decide, ?_, .inl rfl⟩
      have t : tail r 0 = false := h₁
      have t2 : tail (cons false l) = l := rfl
      simp only [step, H28668s, H28668, h₀, Option.some.injEq] at e
      subst e
      simp only [steps, step, H28668, h₀, t, t2, cons_zero, cells r h₀ h₁]
    · refine ⟨1, d', by decide, ?_, .inl rfl⟩
      simp only [step, H28668s, H28668, h₀, Option.some.injEq] at e
      subst e
      simp only [steps, step, H28668, h₀]

theorem follows : ∀ (N : Nat) {c' c d' : Cfg St}, Same c' c → steps H28668s N c' = some d' → ∃ k d, N ≤ k ∧ steps H28668 k c = some d
  | 0, _, c, _, _, _ => ⟨0, c, Nat.le_refl _, rfl⟩
  | N + 1, c', c, d', h, e => by
    simp only [steps] at e
    split at e
    · cases e
    · next m' hm =>
      obtain ⟨k, m, hk, e₁, h'⟩ := follow h hm
      obtain ⟨j, d, hj, e₂⟩ := follows N h' e
      exact ⟨k + j, d, by omega, steps_seq _ e₁ e₂⟩

/-- The machine makes `N` steps if the one without the detour does. -/
theorem of_short {N : Nat} (h : ∃ c, steps H28668s N (blankCfg St.A) = some c) : ∃ c, steps H28668 N (blankCfg St.A) = some c := by
  obtain ⟨d', e⟩ := h
  obtain ⟨k, d, hk, e'⟩ := follows N (.inl rfl) e
  obtain ⟨j, rfl⟩ := Nat.le.dest hk
  exact steps_le _ e'

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`: at least `N` steps counted. -/
def H28668walls (N : Nat) : Bool := decide (N ≤ play H28668s .A .F .E WallNine.ix .A 200000 N)

theorem H28668walls_sound {N : Nat} (h : H28668walls N = true) : ∃ c, steps H28668 N (blankCfg St.A) = some c :=
  of_short (play_ok (s := St.B) (by constructor <;> rfl) (of_decide_eq_true h))

end Detour

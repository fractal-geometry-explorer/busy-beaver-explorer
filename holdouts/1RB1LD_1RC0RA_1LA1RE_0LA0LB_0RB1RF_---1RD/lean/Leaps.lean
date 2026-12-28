import Few
import TM.PowSieve

/-!
# 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD: long runs with rows of doublings at once

`turn` of `Few.lean` is a whole stay in the shape `X`.  Most turns of a round are doublings, `(a, 0, c)` to `(2a + 8, 0, c - a - 6)`, and a
round makes about as many of them as `c` has binary digits.  `leap` makes a row of them at once.
-/

set_option autoImplicit false

namespace H28830.Few

open TM

/-- `j` doublings at once. -/
theorem dbl_many : ∀ (j a c : Nat), a % 3 = 1 → (a + 8) * (2 ^ j - 1) ≤ c → Good (a, 0, c) →
    Go (enc (a, 0, c)) (enc ((a + 8) * 2 ^ j - 8, 0, c + 2 * j - (a + 8) * (2 ^ j - 1))) := by
  intro j
  induction j with
  | zero => intro a c _ _ _; simpa using go_refl _
  | succ j ih =>
    intro a c h3 hc hg
    have hp : 0 < 2 ^ j := Nat.two_pow_pos j
    have e₁ : (a + 8) * (2 ^ (j + 1) - 1) = 2 * ((a + 8) * (2 ^ j - 1)) + (a + 8) := by
      obtain ⟨p, hp⟩ : ∃ p, 2 ^ j = p + 1 := ⟨2 ^ j - 1, by omega⟩
      rw [Nat.pow_succ, hp, show (p + 1) * 2 - 1 = 2 * p + 1 by omega, Nat.add_sub_cancel, Nat.mul_add]; grind
    have e₂ : (2 * a + 8 + 8) * (2 ^ j - 1) = 2 * ((a + 8) * (2 ^ j - 1)) := by rw [← Nat.mul_assoc, show 2 * a + 8 + 8 = 2 * (a + 8) by omega]
    rw [e₁] at hc ⊢
    obtain ⟨a', c', e, ht, -, h⟩ := dbl_turn (x := (a, 0, c)) ⟨h3, rfl, by simp only; omega⟩
    cases e
    have g := turn_good hg ht
    have i := ih (2 * a + 8) (c - a - 6) (by omega) (by rw [e₂]; omega) g
    rw [e₂] at i
    rw [show (a + 8) * 2 ^ (j + 1) = (2 * a + 8 + 8) * 2 ^ j by rw [Nat.pow_succ]; grind,
      show c + 2 * (j + 1) - (2 * ((a + 8) * (2 ^ j - 1)) + (a + 8)) = c - a - 6 + 2 * j - 2 * ((a + 8) * (2 ^ j - 1)) by omega]
    exact (turn_go hg ht).go.trans i

/-- One turn, or a row of doublings. -/
def leap (x : St) : Option St :=
  if x.1 % 3 = 1 ∧ x.2.1 = 0 ∧ 2 * (x.1 + 8) ≤ x.2.2 then
    let s := x.1 + 8
    let j := (x.2.2 / s).log2
    let S := s <<< j
    some (S - 8, 0, x.2.2 + 2 * j + s - S)
  else turn x

theorem leap_go {x y : St} (hx : Good x) (h : leap x = some y) : Go (enc x) (enc y) ∧ Good y := by
  obtain ⟨a, b, c⟩ := x
  unfold leap at h
  split at h
  · next h1 =>
    obtain ⟨h1, h2, h3⟩ := h1
    simp only at h1 h2 h3 h
    subst h2
    cases h
    generalize hj : (c / (a + 8)).log2 = j
    have hq : c / (a + 8) ≠ 0 := by
      have := Nat.div_le_div_right (c := a + 8) (show a + 8 ≤ c by omega)
      rw [Nat.div_self (by omega)] at this; omega
    have h4 : (a + 8) * 2 ^ j ≤ c :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by rw [← hj]; exact Nat.log2_self_le hq)) (Nat.mul_div_le _ _)
    have h5 : (a + 8) * (2 ^ j - 1) + (a + 8) = (a + 8) * 2 ^ j := by
      have hp : 0 < 2 ^ j := Nat.two_pow_pos j
      obtain ⟨p, hp⟩ : ∃ p, 2 ^ j = p + 1 := ⟨2 ^ j - 1, by omega⟩
      rw [hp, Nat.add_sub_cancel]; grind
    have g := dbl_many j a c h1 (by omega) hx
    have hs : a + 8 ≤ (a + 8) * 2 ^ j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
    simp only [Nat.shiftLeft_eq]
    rw [show c + 2 * j + (a + 8) - (a + 8) * 2 ^ j = c + 2 * j - (a + 8) * (2 ^ j - 1) by omega]
    have hg := hx.1
    simp only at hg
    exact ⟨g, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · exact ⟨(turn_go hx h).go, turn_good hx h⟩

/-- Leaps until `c` has more than `B` binary digits. -/
def leaps (B : Nat) : Nat → St → Option St
  | 0, _ => none
  | f + 1, x => if B ≤ x.2.2.log2 then some x else match leap x with
    | none => none
    | some y => leaps B f y

theorem leaps_go {B : Nat} : ∀ (f : Nat) (x y : St), Good x → leaps B f x = some y → Go (enc x) (enc y) := by
  intro f
  induction f with
  | zero => intro x y _ h; cases h
  | succ f ih =>
    intro x y hx h
    unfold leaps at h
    split at h
    · cases h; exact go_refl _
    split at h
    · cases h
    next z hz =>
    obtain ⟨g, hz'⟩ := leap_go hx hz
    exact g.trans (ih z y hz' h)

theorem len_le {t a b c : Nat} (h : steps t init = some (enc (a, b, c))) : c ≤ t := by
  cases c with
  | zero => omega
  | succ c =>
    have hr : ∀ (n i : Nat) (X : Tape), i < n → rep n [true] X i = true := by
      intro n
      induction n with
      | zero => intro i X h; omega
      | succ n ih =>
        intro i X h
        cases i with
        | zero => rfl
        | succ i => exact ih i X (by omega)
    have := TM.PowSieve.time_ge h (i := c + 1) (Or.inr (hr (c + 1) c _ (by omega)))
    omega

def far (e B f : Nat) : Bool := match leaps B f (2, 0, 3) with
  | some y => decide (10 ^ e ≤ y.2.2)
  | none => false

/-- **Bounded run.** If `far e B f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B f : Nat} (h : far e B f = true) : ∀ s, s ≤ 10 ^ e → ∃ c, steps s init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next y e0 =>
  obtain ⟨n, hn⟩ := leaps_go f _ y ⟨by decide, by decide, by decide⟩ e0
  have h1 := steps_seq _ blank_to_X hn
  exact TM.PowSieve.runs_to fun _ => ⟨_, _, Nat.le_trans (of_decide_eq_true h) (len_le h1), h1⟩

end H28830.Few

#print axioms H28830.Few.far_sound

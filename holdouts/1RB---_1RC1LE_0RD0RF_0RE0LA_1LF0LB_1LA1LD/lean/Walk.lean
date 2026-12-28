import Leap
import TM.ScaleWalk

/-!
# 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD: many rounds at once

With `g = (m + 7) / 2` and `V = x + g` the steps of the sample map with `m` odd are linear and lose no digits:

* a step C with `s = 0` takes `(g, V)` to `(2g, V + 1)`, a step A to `(2g - V + 2, V + 3)`, and `V - 2g` decides between them;
* a step C with `s = 1` ends the round: with the B phase and the step R that follow it leads to `(g₀, 2 (V - g) + 1 + g₀)`, where `g₀` is 4 or 5
  for `V` even or odd;
* the row of `i` steps C that opens a round takes `(g₀, V)` to `(2^i g₀, V + i)`.

The parity of `V` flips at every single step, so it is known without looking at `V`: **no step reads a last digit**.  Which way the map goes is
decided by the leading digits of `g`, `V` and `u = 2^i` alone, and `TM.ScaleWalk` makes many rounds at once.  The table is a mirror of the one of
1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB, started in another state, and its walk is the same up to the constants.
-/

set_option autoImplicit false

namespace H26350

open TM TM.ScaleWalk

/-- Odd `m` with `s = 0` or `s = 1`, and the start of a round. -/
inductive Ph where
  | C
  | A
  | E

/-- The phase, whether `V` is odd, and `i` with `u = 2^i`. -/
abbrev Key := Ph × Bool × Nat

/-- `g` at the start of a round, when `V` is odd or even. -/
def g0 (w : Bool) : Nat := if w then 4 else 5

def flipBy (w : Bool) (i : Nat) : Bool := if i % 2 = 0 then w else !w

/-- The map on `(u, g, V)`. -/
def W : ScaleWalk.Map Key where
  c := 3
  step
    | (.C, w, i) => ⟨⟨0, -2, 1, 0⟩, ⟨(.C, !w, i), 0, ⟨0, 2, 0, 0⟩, ⟨0, 0, 1, 1⟩⟩, ⟨(.A, !w, i), 0, ⟨0, 2, -1, 2⟩, ⟨0, 0, 1, 3⟩⟩⟩
    | (.A, w, i) => ⟨⟨0, -2, 1, 0⟩, ⟨(.E, !w, i), 0, ⟨0, 0, 0, 0⟩, ⟨0, -2, 2, 1 + g0 (!w)⟩⟩, ⟨(.C, !w, i), 0, ⟨0, 2, -1, 2⟩, ⟨0, 0, 1, 3⟩⟩⟩
    | (.E, w, i) => ⟨⟨-10, 0, 1, 0⟩, ⟨(.E, w, i + 1), 1, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
        ⟨(.C, flipBy w i, i), 0, ⟨g0 w, 0, 0, 0⟩, ⟨0, 0, 1, i⟩⟩⟩

def On (p : Nat × Nat × Bool) : Prop := ∃ a, orbit a = some p

theorem on_iter {p q : Nat × Nat × Bool} (i : Nat) (h : On p) (e : iter i p = some q) : On q := by
  obtain ⟨a, ha⟩ := h; exact ⟨a + i, by rw [orbit_add i a p ha, e]⟩

theorem on_step {x m : Nat} {s : Bool} {q : Nat × Nat × Bool} (h : On (x, m, s)) (e : mstep x m s = some q) : On q := by
  refine on_iter 1 h ?_
  simp only [iter, e]

/-- `m` odd: `x` pairs and `m = 2g - 7`. -/
def Mid (s w : Bool) (i : Nat) (g x : Nat) : Prop :=
  5 * 2 ^ i + 2 ≤ g + x ∧ w = decide ((g + x) % 2 = 1) ∧ 4 ≤ g ∧ 1 ≤ x ∧ On (x, 2 * g - 7, s)

def P : Key → Int → Int → Int → Prop
  | (.C, w, i), u, a, y => u = 2 ^ i ∧ ∃ g x : Nat, a = g ∧ y = (g + x : Nat) ∧ Mid false w i g x
  | (.A, w, i), u, a, y => u = 2 ^ i ∧ ∃ g x : Nat, a = g ∧ y = (g + x : Nat) ∧ Mid true w i g x
  | (.E, w, i), u, _, y => u = 2 ^ i ∧ ∃ x : Nat, y = (g0 w + x : Nat) ∧ Mid false w i (g0 w) x

theorem parity_flip {w : Bool} {a b : Nat} (hw : w = decide (a % 2 = 1)) (h : b % 2 = (a + 1) % 2) : (!w) = decide (b % 2 = 1) := by
  subst hw
  by_cases h1 : a % 2 = 1
  · rw [decide_eq_true h1, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true (by omega)]; rfl

/-- A step C. -/
theorem stepC {g x : Nat} (s : Bool) (hg : 4 ≤ g) (hx : g ≤ x) :
    mstep x (2 * g - 7) s = some (x + 1 - g, 4 * g - 7 - (if s then 1 else 0), s) := by
  unfold mstep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- A step A; for `x + 2 = g` and `s = 0` the map has the other rule A'. -/
theorem stepA {g x : Nat} (s : Bool) (h4 : 4 ≤ g) (hx : 1 ≤ x) (hg : x + 3 ≤ g) :
    mstep x (2 * g - 7) s = some (2 * x + 1, 2 * (g + 2 - x) - 7, !s) := by
  unfold mstep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true, true_and]
  omega

/-- The end of a round: the last step C, the B phase and the step R. -/
theorem round_end {g x : Nat} (hg : 4 ≤ g) (hx : g ≤ x) (o : On (x, 2 * g - 7, true)) :
    On (2 * x + 1, 2 * (if (g + x) % 2 = 0 then 4 else 5) - 7, false) := by
  have o1 := on_step o (stepC true hg hx)
  rw [ite_eq_left rfl, show 4 * g - 7 - 1 = 2 * (2 * g - 4) by omega] at o1
  have o2 := on_iter _ o1 (bphase (x + 1 - g) (2 * g - 4) true)
  have e : ∀ s, mstep 0 (2 * (2 * g - 4) + 4 * (x + 1 - g)) s = some (2 * x + 1, if s then 3 else 1, false) := by
    intro s; unfold mstep
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
  have o3 := on_step o2 (e _)
  by_cases hp : (g + x) % 2 = 0
  · rw [ite_eq_right (show ¬ (x + 1 - g) % 2 = 0 by omega)] at o3
    rw [ite_eq_left hp]; exact o3
  · rw [ite_eq_left (show (x + 1 - g) % 2 = 0 by omega)] at o3
    rw [ite_eq_right hp]; exact o3

theorem turn {s w : Bool} {i g x : Nat} (m : Mid s w i g x) (hx : x + 3 ≤ g) : Mid (!s) (!w) i (g + 2 - x) (2 * x + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := m
  exact ⟨by omega, parity_flip h2 (by omega), by omega, by omega, on_step h5 (stepA s h3 h4 hx)⟩

theorem rule : ScaleWalk.Rule W P where
  hi := by
    rintro ⟨ph, w, i⟩ u a y hp hc
    cases ph
    · obtain ⟨hu, g, x, rfl, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      refine ⟨by simp only [W]; omega, 2 * g, x + 1 - g, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, ?_⟩
      refine ⟨by omega, parity_flip h2 (by omega), by omega, by omega, ?_⟩
      have := on_step h5 (stepC false h3 (by omega))
      rw [ite_eq_right (by decide), show 4 * g - 7 - 0 = 2 * (2 * g) - 7 by omega] at this
      exact this
    · obtain ⟨hu, g, x, rfl, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      have o := round_end h3 (by omega) h5
      have e : g0 (!w) = (if (g + x) % 2 = 0 then 4 else 5) := by
        rw [h2]; unfold g0
        by_cases hp : (g + x) % 2 = 0
        · rw [ite_eq_left hp, decide_eq_false (by omega)]; rfl
        · rw [ite_eq_right hp, decide_eq_true (by omega)]; rfl
      have e2 : g0 (!w) = 4 ∧ (g + x) % 2 = 0 ∨ g0 (!w) = 5 ∧ (g + x) % 2 = 1 := by
        rw [e]; by_cases hp : (g + x) % 2 = 0
        · rw [ite_eq_left hp]; omega
        · rw [ite_eq_right hp]; omega
      rw [← e] at o
      refine ⟨by simp only [W]; omega, 2 * x + 1, by simp only [W, Row.at]; omega, ?_⟩
      exact ⟨by omega, parity_flip h2 (by omega), by omega, by omega, o⟩
    · obtain ⟨hu, x, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      have e : (2 : Nat) ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      have e' : ((2 : Int) ^ (i + 1)) = 2 * 2 ^ i := by rw [Int.pow_succ, Int.mul_comm]
      have e3 : ((2 ^ i : Nat) : Int) = 2 ^ i := by push_cast; rfl
      exact ⟨by simp only [W]; rw [e', hu]; rfl, x, by simp only [W, Row.at]; omega, by omega, h2, h3, h4, h5⟩
  lo := by
    rintro ⟨ph, w, i⟩ u a y hp hc
    cases ph
    · obtain ⟨hu, g, x, rfl, rfl, m⟩ := hp
      simp only [W, Row.at] at hc
      have := m.2.2.1
      exact ⟨by simp only [W]; omega, g + 2 - x, 2 * x + 1, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, turn m (by omega)⟩
    · obtain ⟨hu, g, x, rfl, rfl, m⟩ := hp
      simp only [W, Row.at] at hc
      have := m.2.2.1
      exact ⟨by simp only [W]; omega, g + 2 - x, 2 * x + 1, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, turn m (by omega)⟩
    · obtain ⟨hu, x, rfl, h1, h2, h3, h4, h5⟩ := hp
      have e3 : ((2 ^ i : Nat) : Int) = 2 ^ i := by push_cast; rfl
      have h6 : g0 w ≤ 5 := by unfold g0; split <;> omega
      have h7 : g0 w * 2 ^ i ≤ 5 * 2 ^ i := Nat.mul_le_mul_right _ h6
      have h8 : g0 w ≤ g0 w * 2 ^ i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)
      have c := chain_steps_n i x (g0 w - 4)
      rw [show g0 w - 4 + 4 = g0 w by omega, show 2 * (g0 w - 4) + 1 = 2 * g0 w - 7 by omega] at c
      have o := on_iter i h5 (c (by omega))
      rw [show 2 * (g0 w * 2 ^ i - 4) + 1 = 2 * (g0 w * 2 ^ i) - 7 by omega] at o
      have e4 : (g0 w : Int) * u = (g0 w * 2 ^ i : Nat) := by rw [hu, Int.natCast_mul, e3]
      refine ⟨by simp only [W]; omega, g0 w * 2 ^ i, x + i + g0 w - g0 w * 2 ^ i, ?_, ?_, by omega, ?_, by omega, by omega, o⟩
      · simp only [W, Row.at]; omega
      · simp only [W, Row.at]; omega
      · rw [show g0 w * 2 ^ i + (x + i + g0 w - g0 w * 2 ^ i) = g0 w + x + i by omega]
        show flipBy w i = _
        unfold flipBy
        by_cases hi : i % 2 = 0
        · rw [ite_eq_left hi]; exact h2.trans (decide_eq_decide.mpr (by omega))
        · rw [ite_eq_right hi]; exact parity_flip h2 (by omega)

/-! ## The start and the end -/

/-- The point of the sample map. -/
def point : Key → Int → Int → Nat × Nat × Bool
  | (.C, _, _), a, y => ((y - a).toNat, 2 * a.toNat - 7, false)
  | (.A, _, _), a, y => ((y - a).toNat, 2 * a.toNat - 7, true)
  | (.E, w, _), _, y => ((y - g0 w).toNat, 2 * g0 w - 7, false)

theorem point_on (s : Key) (u a y : Int) (h : P s u a y) : On (point s a y) := by
  obtain ⟨ph, w, i⟩ := s
  cases ph
  · obtain ⟨-, g, x, rfl, rfl, -, -, -, -, h5⟩ := h
    simp only [point]; rw [Int.toNat_natCast, show ((g + x : Nat) - g : Int).toNat = x by omega]; exact h5
  · obtain ⟨-, g, x, rfl, rfl, -, -, -, -, h5⟩ := h
    simp only [point]; rw [Int.toNat_natCast, show ((g + x : Nat) - g : Int).toNat = x by omega]; exact h5
  · obtain ⟨-, x, rfl, -, -, -, -, h5⟩ := h
    simp only [point]; rw [show ((g0 w + x : Nat) - g0 w : Int).toNat = x by omega]; exact h5

/-- A B phase of at least `T` steps starts within `n` leaps. -/
def phaseIn (T : Nat) : Nat → Nat × Nat × Bool → Bool
  | 0, _ => false
  | n + 1, p =>
    if p.2.1 % 2 = 0 ∧ T + 2 * p.1 ≤ 6 * (p.1 * p.1) then true else
    match leap p with
    | some q => phaseIn T n q
    | none => false

theorem phaseIn_sound {T : Nat} : ∀ n p, On p → phaseIn T n p = true → ∃ c, steps T init = some c := by
  intro n
  induction n with
  | zero => intro p _ h; cases h
  | succ n ih =>
    intro p o h
    simp only [phaseIn] at h
    split at h
    · next hc =>
      obtain ⟨x, m, s⟩ := p
      obtain ⟨hm, hT⟩ := hc
      simp only at hm hT
      obtain ⟨b, hb⟩ := o
      obtain ⟨k₁, _, h₁⟩ := orbit_reach b _ _ _ hb
      obtain ⟨k₂, hk₂, c, h₂⟩ := bphase_long x (m / 2) s
      rw [← Kc_even, show 2 * (m / 2) = m by omega] at h₂
      have h := steps_seq trans h₁ h₂
      obtain ⟨r, hr⟩ : ∃ r, k₁ + k₂ = T + r := ⟨k₁ + k₂ - T, by omega⟩
      rw [hr] at h
      exact TM.steps_le trans h
    · split at h
      · next q hq =>
        obtain ⟨i, _, hi⟩ := leap_spec p
        exact ih q (on_iter i o (by rw [hi, hq])) h
      · cases h

/-- `N` leaps to the start of a round, then jumps until `V` has more than `B` binary digits; at most 1,000 leaps later a B phase of at least `T`
steps starts. -/
def far (T N B f : Nat) : Bool :=
  match leaps N (7, 1, false) with
  | some (x, m, false) =>
    let w := decide (m = 1)
    if m = 2 * g0 w - 7 ∧ x % 2 = 1 ∧ 5 ≤ x then
      match run W B f (.E, w, 0) 1 0 ((g0 w + x : Nat) : Int) with
      | some (s, _, a, y) => phaseIn T 1000 (point s a y)
      | none => false
    else false
  | _ => false

/-- **Bounded run.** If `far T N B f` evaluates to `true`, the machine makes `T` steps without a halt. -/
theorem no_halt_of_far {T N B f : Nat} (h : far T N B f = true) : ∃ c, steps T init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next x m hl =>
  obtain ⟨b, _, hb⟩ := leaps_orbit N 0 (7, 1, false) rfl
  rw [hl] at hb
  simp only at h
  generalize decide (m = 1) = w at h
  split at h
  case isFalse => cases h
  next hc =>
  obtain ⟨rfl, h2, h3⟩ := hc
  split at h
  case h_2 => cases h
  next s u a y hr =>
  have h4 : g0 w = 4 ∧ w = true ∨ g0 w = 5 ∧ w = false := by cases w <;> simp [g0]
  have hp : P (.E, w, 0) 1 0 ((g0 w + x : Nat) : Int) := by
    refine ⟨rfl, x, rfl, by rw [Nat.pow_zero]; omega, ?_, by omega, by omega, b, hb⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5, decide_eq_true (by omega)]
    · rw [h4, h5, decide_eq_false (by omega)]
  exact phaseIn_sound 1000 _ (point_on _ _ _ _ (run_sound rule B f _ _ _ _ _ _ _ _ hp hr).1) h

end H26350

#print axioms H26350.no_halt_of_far

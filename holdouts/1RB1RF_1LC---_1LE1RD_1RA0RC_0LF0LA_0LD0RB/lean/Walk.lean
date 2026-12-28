import Leap
import TM.ScaleWalk

/-!
# 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB: many epochs at once

With `h = (n + 7) / 2` and `W = h + k` the steps of the left-end map with `n` odd are linear and lose no digits:

* a doubling takes `(h, W)` to `(2h, W + 1)`, a failed doubling to `(2h - W + 3, W + 3)`, and `W - 2h` decides between them;
* the end of an epoch, with its drain and conversion, takes it to `(h₀, 2 (W - h) + h₀)`, where `h₀` is 4 or 5 for `W` odd or even;
* the row of `i` doublings that opens an epoch takes `(h₀, W)` to `(2^i h₀, W + i)`.

The parity of `W` flips at every single step, so it is known without looking at `W`: **no step reads a last digit**.  Which way the map goes is
decided by the leading digits of `h`, `W` and `u = 2^i` alone, and `TM.ScaleWalk` makes many epochs at once.
-/

set_option autoImplicit false

namespace H132148

open TM TM.ScaleWalk

inductive Ph where
  | D
  | A
  | E

/-- The phase (`E`: an epoch starts), whether `W` is odd, and `i` with `u = 2^i`. -/
abbrev Key := Ph × Bool × Nat

/-- `h` at the start of an epoch, when `W` is odd or even. -/
def h0 (w : Bool) : Nat := if w then 5 else 4

def flipBy (w : Bool) (i : Nat) : Bool := if i % 2 = 0 then w else !w

/-- The map on `(u, h, W)`. -/
def W : ScaleWalk.Map Key where
  c := 2
  step
    | (.D, w, i) => ⟨⟨0, -2, 1, 0⟩, ⟨(.D, !w, i), 0, ⟨0, 2, 0, 0⟩, ⟨0, 0, 1, 1⟩⟩, ⟨(.A, !w, i), 0, ⟨0, 2, -1, 3⟩, ⟨0, 0, 1, 3⟩⟩⟩
    | (.A, w, i) => ⟨⟨0, -2, 1, 0⟩, ⟨(.E, !w, i), 0, ⟨0, 0, 0, 0⟩, ⟨0, -2, 2, h0 (!w)⟩⟩, ⟨(.D, !w, i), 0, ⟨0, 2, -1, 3⟩, ⟨0, 0, 1, 3⟩⟩⟩
    | (.E, w, i) => ⟨⟨-10, 0, 1, 0⟩, ⟨(.E, w, i + 1), 1, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩,
        ⟨(.D, flipBy w i, i), 0, ⟨h0 w, 0, 0, 0⟩, ⟨0, 0, 1, i⟩⟩⟩

def On (x : Sd × Nat × Nat) : Prop := ∃ a, orbit a = some x

theorem on_iter {x y : Sd × Nat × Nat} (i : Nat) (h : On x) (e : iter i x = some y) : On y := by
  obtain ⟨a, ha⟩ := h; exact ⟨a + i, by rw [orbit_add a i x ha, e]⟩

theorem on_step {x y : Sd × Nat × Nat} (h : On x) (e : emap x = some y) : On y := on_iter 1 h (by rw [iter_one, e])

/-- `D` or `A` with `n` odd. -/
def Mid (s : Sd) (w : Bool) (i : Nat) (h k : Nat) : Prop :=
  5 * 2 ^ i + 2 ≤ h + k ∧ w = decide ((h + k) % 2 = 1) ∧ 4 ≤ h ∧ 2 ≤ k ∧ On (s, 2 * h - 7, k)

def P : Key → Int → Int → Int → Prop
  | (.D, w, i), u, x, y => u = 2 ^ i ∧ ∃ h k : Nat, x = h ∧ y = (h + k : Nat) ∧ Mid .D w i h k
  | (.A, w, i), u, x, y => u = 2 ^ i ∧ ∃ h k : Nat, x = h ∧ y = (h + k : Nat) ∧ Mid .A w i h k
  | (.E, w, i), u, _, y => u = 2 ^ i ∧ ∃ k : Nat, y = (h0 w + k : Nat) ∧ Mid .D w i (h0 w) k

theorem parity_flip {w : Bool} {a b : Nat} (hw : w = decide (a % 2 = 1)) (h : b % 2 = (a + 1) % 2) : (!w) = decide (b % 2 = 1) := by
  subst hw
  by_cases h1 : a % 2 = 1
  · rw [decide_eq_true h1, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true (by omega)]; rfl

/-- The end of an epoch: the last doubling, the drain and the conversion. -/
theorem epoch_end {h k : Nat} (hh : 4 ≤ h) (hk : h ≤ k) (o : On (.A, 2 * h - 7, k)) :
    On (.D, 2 * (if (h + k) % 2 = 1 then 4 else 5) - 7, 2 * k) := by
  have o1 : On (.A, 4 * h - 8, 0 + 1 + (k - h)) := on_step o (by emap_tac)
  have o2 := on_iter _ o1 (drains (k - h) .A (4 * h - 8) 0 (by omega))
  by_cases hp : (k - h) % 2 = 0
  · have e : othn (k - h) .A = .A := by unfold othn; rw [ite_t hp]
    rw [e] at o2
    have o3 : On (.D, 4 * k - 1, 0) := on_step o2 (by emap_tac)
    rw [ite_f (by omega)]
    exact on_step o3 (by emap_tac)
  · have e : othn (k - h) .A = .D := by unfold othn; rw [ite_f hp]; rfl
    rw [e] at o2
    have o3 : On (.A, 4 * k - 1, 0) := on_step o2 (by emap_tac)
    rw [ite_t (by omega)]
    exact on_step o3 (by emap_tac)

theorem failed {s : Sd} {w : Bool} {i h k : Nat} (m : Mid s w i h k) (hk : k + 2 ≤ h) : Mid (oth s) (!w) i (h + 3 - k) (2 * k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := m
  exact ⟨by omega, parity_flip h2 (by omega), by omega, by omega, on_step h5 (by emap_tac)⟩

theorem rule : ScaleWalk.Rule W P where
  hi := by
    rintro ⟨ph, w, i⟩ u x y hp hc
    cases ph
    · obtain ⟨hu, h, k, rfl, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      refine ⟨by simp only [W]; omega, 2 * h, k + 1 - h, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, ?_⟩
      exact ⟨by omega, parity_flip h2 (by omega), by omega, by omega, on_step h5 (by emap_tac)⟩
    · obtain ⟨hu, h, k, rfl, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      have o := epoch_end h3 (by omega) h5
      have e : (if (h + k) % 2 = 1 then 4 else 5) = h0 (!w) := by
        rw [h2]; unfold h0
        by_cases hp : (h + k) % 2 = 1
        · rw [ite_t hp, decide_eq_true hp]; rfl
        · rw [ite_f hp, decide_eq_false hp]; rfl
      have e2 : h0 (!w) = 4 ∧ (h + k) % 2 = 1 ∨ h0 (!w) = 5 ∧ (h + k) % 2 = 0 := by
        rw [← e]; by_cases hp : (h + k) % 2 = 1
        · rw [ite_t hp]; omega
        · rw [ite_f hp]; omega
      rw [e] at o
      refine ⟨by simp only [W]; omega, 2 * k, by simp only [W, Row.at]; omega, ?_⟩
      exact ⟨by omega, parity_flip h2 (by omega), by omega, by omega, o⟩
    · obtain ⟨hu, k, rfl, h1, h2, h3, h4, h5⟩ := hp
      simp only [W, Row.at] at hc
      have e : (2 : Nat) ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      have e' : ((2 : Int) ^ (i + 1)) = 2 * 2 ^ i := by rw [Int.pow_succ, Int.mul_comm]
      have e3 : ((2 ^ i : Nat) : Int) = 2 ^ i := by push_cast; rfl
      exact ⟨by simp only [W]; rw [e', hu]; rfl, k, by simp only [W, Row.at]; omega, by omega, h2, h3, h4, h5⟩
  lo := by
    rintro ⟨ph, w, i⟩ u x y hp hc
    cases ph
    · obtain ⟨hu, h, k, rfl, rfl, m⟩ := hp
      simp only [W, Row.at] at hc
      have := m.2.2.1
      exact ⟨by simp only [W]; omega, h + 3 - k, 2 * k, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, failed m (by omega)⟩
    · obtain ⟨hu, h, k, rfl, rfl, m⟩ := hp
      simp only [W, Row.at] at hc
      have := m.2.2.1
      exact ⟨by simp only [W]; omega, h + 3 - k, 2 * k, by simp only [W, Row.at]; omega, by simp only [W, Row.at]; omega, failed m (by omega)⟩
    · obtain ⟨hu, k, rfl, h1, h2, h3, h4, h5⟩ := hp
      have e3 : ((2 ^ i : Nat) : Int) = 2 ^ i := by push_cast; rfl
      have h6 : h0 w ≤ 5 := by unfold h0; split <;> omega
      have h7 : 2 ^ i * h0 w ≤ 5 * 2 ^ i := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h6
      have h8 : h0 w ≤ 2 ^ i * h0 w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
      have o := on_iter i h5 (dbl (h0 w) h3 i k (by omega))
      have e4 : (h0 w : Int) * u = (2 ^ i * h0 w : Nat) := by rw [hu, Int.natCast_mul, e3, Int.mul_comm]
      refine ⟨by simp only [W]; omega, 2 ^ i * h0 w, k + h0 w + i - 2 ^ i * h0 w, ?_, ?_, by omega, ?_, by omega, by omega, o⟩
      · simp only [W, Row.at]; omega
      · simp only [W, Row.at]; omega
      · rw [show 2 ^ i * h0 w + (k + h0 w + i - 2 ^ i * h0 w) = h0 w + k + i by omega]
        show flipBy w i = _
        unfold flipBy
        by_cases hi : i % 2 = 0
        · rw [ite_t hi]; exact h2.trans (decide_eq_decide.mpr (by omega))
        · rw [ite_f hi]; exact parity_flip h2 (by omega)

/-! ## The start and the end -/

/-- The state of the left-end map. -/
def back : Key → Int → Int → Sd × Nat × Nat
  | (.D, _, _), x, y => (.D, 2 * x.toNat - 7, (y - x).toNat)
  | (.A, _, _), x, y => (.A, 2 * x.toNat - 7, (y - x).toNat)
  | (.E, w, _), _, y => (.D, 2 * h0 w - 7, (y - h0 w).toNat)

theorem back_on (s : Key) (u x y : Int) (h : P s u x y) : On (back s x y) := by
  obtain ⟨ph, w, i⟩ := s
  cases ph
  · obtain ⟨-, h, k, rfl, rfl, -, -, -, -, h5⟩ := h
    simp only [back]; rw [Int.toNat_natCast, show ((h + k : Nat) - h : Int).toNat = k by omega]; exact h5
  · obtain ⟨-, h, k, rfl, rfl, -, -, -, -, h5⟩ := h
    simp only [back]; rw [Int.toNat_natCast, show ((h + k : Nat) - h : Int).toNat = k by omega]; exact h5
  · obtain ⟨-, k, rfl, -, -, -, -, h5⟩ := h
    simp only [back]; rw [show ((h0 w + k : Nat) - h0 w : Int).toNat = k by omega]; exact h5

/-- A drain of at least `T` steps starts within `n` leaps. -/
def drainIn (T : Nat) : Nat → Sd × Nat × Nat → Bool
  | 0, _ => false
  | n + 1, x =>
    if x.2.1 % 2 = 0 ∧ 1 ≤ x.2.2 ∧ T ≤ 6 * ((x.2.2 - 1) * (x.2.2 - 1)) then true else
    match leap x with
    | some y => drainIn T n y
    | none => false

theorem drainIn_sound {T : Nat} : ∀ n x, On x → drainIn T n x = true → ∃ c, steps T init = some c := by
  intro n
  induction n with
  | zero => intro x _ h; cases h
  | succ n ih =>
    intro x o h
    simp only [drainIn] at h
    split at h
    · next hc =>
      obtain ⟨s, m, k⟩ := x
      obtain ⟨hn, hk, hT⟩ := hc
      simp only at hn hk hT
      obtain ⟨a, ha⟩ := o
      obtain ⟨t, _, ht⟩ := orbit_reach a _ ha
      obtain ⟨t', ht', c, hc⟩ := drain_long (k - 1) s (m / 2) 0
      rw [show 2 * (m / 2) = m by omega, show 0 + 1 + (k - 1) = k by omega] at hc
      have h := steps_seq trans ht hc
      obtain ⟨r, hr⟩ : ∃ r, t + t' = T + r := ⟨t + t' - T, by omega⟩
      rw [hr] at h
      exact TM.steps_le trans h
    · split at h
      · next y hy =>
        obtain ⟨i, _, hi⟩ := leap_spec x
        exact ih y (on_iter i o (by rw [hi, hy])) h
      · cases h

/-- `N` leaps to the start of an epoch, then jumps until `W` has more than `B` binary digits; at most 1,000 leaps later a drain of at least `T`
steps starts. -/
def far (T N B f : Nat) : Bool :=
  match leaps N (.D, 3, 0) with
  | some (.D, n, k) =>
    let w := decide (n = 3)
    if n = 2 * h0 w - 7 ∧ k % 2 = 0 ∧ 5 ≤ k then
      match run W B f (.E, w, 0) 1 0 ((h0 w + k : Nat) : Int) with
      | some (s, _, x, y) => drainIn T 1000 (back s x y)
      | none => false
    else false
  | _ => false

/-- **Bounded run.** If `far T N B f` evaluates to `true`, the machine makes `T` steps without a halt. -/
theorem no_halt_of_far {T N B f : Nat} (h : far T N B f = true) : ∃ c, steps T init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next n k hl =>
  obtain ⟨b, _, hb⟩ := leaps_orbit N 0 (.D, 3, 0) rfl
  rw [hl] at hb
  simp only at h
  generalize decide (n = 3) = w at h
  split at h
  case isFalse => cases h
  next hc =>
  obtain ⟨rfl, h2, h3⟩ := hc
  split at h
  case h_2 => cases h
  next s u x y hr =>
  have h4 : h0 w = 5 ∧ w = true ∨ h0 w = 4 ∧ w = false := by cases w <;> simp [h0]
  have hp : P (.E, w, 0) 1 0 ((h0 w + k : Nat) : Int) := by
    refine ⟨rfl, k, rfl, by rw [Nat.pow_zero]; omega, ?_, by omega, by omega, b, hb⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5, decide_eq_true (by omega)]
    · rw [h4, h5, decide_eq_false (by omega)]
  exact drainIn_sound 1000 _ (back_on _ _ _ _ (run_sound rule B f _ _ _ _ _ _ _ _ hp hr).1) h

end H132148

#print axioms H132148.no_halt_of_far

import Rare
import TM.MixedWalk

/-!
# Many passes at once

The map of `Map.lean` in the form of `TM/MixedWalk.lean`: a pass reads the last three binary digits of `n` at a tail `X k`, `Y k` and the last
one at `1`, `Z k`.  With it `far` runs whole blocks of passes.  `P T n`: the machine comes from blank tape to the E-event `Ev n T`, in `n²`
steps or more.
-/

set_option autoImplicit false

namespace H70770.Far

open TM TM.MixedWalk H70770.Rare

def W : Walk Tail where
  bits | .X _ | .Y _ => 3 | _ => 1
  mul | .X _ | .Y _ => 9 | _ => 3
  nxt
    | .one, r => if r = 0 then some (.one, 3) else some (.X 0, 2)
    | .X t, r => let p := nextX t (r + 8); some (p.1, (p.2.1 - 9 : Nat))
    | .Y t, r => let p := nextY t (r + 8); some (p.1, (p.2.1 - 9 : Nat))
    | .Z t, r => if t = 0 then none else if r = 0 then some (.one, - (3 * ((3 * t - 2) / 2) : Nat)) else some (.X 0, - (3 * ((3 * t - 2) / 2) : Nat) - 1)
  need | .X _ | .Y _ => 8 | .one => 2 | .Z t => 12 * t + 12

def P (T : Tail) (n : Nat) : Prop := ∃ t, steps t init = some (Ev n T) ∧ n * n ≤ t

/-- `m (m - 1) / 2` as a number of its own. -/
theorem tri (m : Nat) : m * m = 2 * (m * (m - 1) / 2) + m := by
  rcases m with _ | m
  · rfl
  · have h : (m + 1) * m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [Nat.mul_mod, h]; simp
      · rw [Nat.mul_mod, show (m + 1) % 2 = 0 by omega]; simp
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ _ _
    rw [Nat.add_sub_cancel]; omega

/-- A pass that ends with `n` takes `n²` steps or more. -/
def Sq (p : Tail × Nat × Nat) : Prop := p.2.1 * p.2.1 ≤ p.2.2

theorem sq_fcX0 (m t : Nat) : Sq (fcX0 m t) := by
  have h := tri m
  unfold fcX0; split <;> (try split) <;>
    simp only [Sq, T_cX0_g2, T_cX0_t0, T_cX0_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcX1 (m t : Nat) : Sq (fcX1 m t) := by
  have h := tri m
  unfold fcX1; split <;> (try split) <;>
    simp only [Sq, T_cX1_g1, T_cX1_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcX2 (m t : Nat) : Sq (fcX2 m t) := by
  have h := tri m
  unfold fcX2
  simp only [Sq, T_cX2_g0]
  generalize m * (m - 1) / 2 = A at *
  grind

theorem sq_fcX3 (m t : Nat) : Sq (fcX3 m t) := by
  have h := tri m
  unfold fcX3; split <;> (try split) <;>
    simp only [Sq, T_cX3_g1, T_cX3_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcX4 (m t : Nat) : Sq (fcX4 m t) := by
  have h := tri m
  unfold fcX4
  simp only [Sq, T_cX4_g0]
  generalize m * (m - 1) / 2 = A at *
  grind

theorem sq_fcX5 (m t : Nat) : Sq (fcX5 m t) := by
  have h := tri m
  unfold fcX5; split <;> (try split) <;>
    simp only [Sq, T_cX5_g3, T_cX5_t0, T_cX5_t1, T_cX5_t2] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcX6 (m t : Nat) : Sq (fcX6 m t) := by
  have h := tri m
  unfold fcX6; split <;> (try split) <;>
    simp only [Sq, T_cX6_g2, T_cX6_t0, T_cX6_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcX7 (m t : Nat) : Sq (fcX7 m t) := by
  have h := tri m
  unfold fcX7; split <;> (try split) <;>
    simp only [Sq, T_cX7_e1, T_cX7_o1, T_cX7_t0, T_cX7_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY0 (m t : Nat) : Sq (fcY0 m t) := by
  have h := tri m
  unfold fcY0; split <;> (try split) <;>
    simp only [Sq, T_cY0_g3, T_cY0_t0, T_cY0_t1, T_cY0_t2] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY1 (m t : Nat) : Sq (fcY1 m t) := by
  have h := tri m
  unfold fcY1; split <;> (try split) <;>
    simp only [Sq, T_cY1_g2, T_cY1_t0, T_cY1_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY2 (m t : Nat) : Sq (fcY2 m t) := by
  have h := tri m
  unfold fcY2; split <;> (try split) <;>
    simp only [Sq, T_cY2_e1, T_cY2_o1, T_cY2_t0, T_cY2_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY3 (m t : Nat) : Sq (fcY3 m t) := by
  have h := tri m
  unfold fcY3; split <;> (try split) <;>
    simp only [Sq, T_cY3_g2, T_cY3_t0, T_cY3_t1] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY4 (m t : Nat) : Sq (fcY4 m t) := by
  have h := tri m
  unfold fcY4; split <;> (try split) <;>
    simp only [Sq, T_cY4_g1, T_cY4_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY5 (m t : Nat) : Sq (fcY5 m t) := by
  have h := tri m
  unfold fcY5; split <;> (try split) <;>
    simp only [Sq, T_cY5_g1, T_cY5_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY6 (m t : Nat) : Sq (fcY6 m t) := by
  have h := tri m
  unfold fcY6; split <;> (try split) <;>
    simp only [Sq, T_cY6_g1, T_cY6_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_fcY7 (m t : Nat) : Sq (fcY7 m t) := by
  have h := tri m
  unfold fcY7; split <;> (try split) <;>
    simp only [Sq, T_cY7_g1, T_cY7_t0] <;> generalize m * (m - 1) / 2 = A at * <;> grind

theorem sq_nextX (t q r : Nat) (hq : 1 ≤ q) : Sq (nextX t (8 * q + r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [show 8 * (m + 1) + r = 8 * m + r + 8 by omega]
  simp only [nextX]
  split
  · exact sq_fcX0 _ t
  · exact sq_fcX1 _ t
  · exact sq_fcX2 _ t
  · exact sq_fcX3 _ t
  · exact sq_fcX4 _ t
  · exact sq_fcX5 _ t
  · exact sq_fcX6 _ t
  · exact sq_fcX7 _ t

theorem sq_nextY (t q r : Nat) (hq : 1 ≤ q) : Sq (nextY t (8 * q + r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [show 8 * (m + 1) + r = 8 * m + r + 8 by omega]
  simp only [nextY]
  split
  · exact sq_fcY0 _ t
  · exact sq_fcY1 _ t
  · exact sq_fcY2 _ t
  · exact sq_fcY3 _ t
  · exact sq_fcY4 _ t
  · exact sq_fcY5 _ t
  · exact sq_fcY6 _ t
  · exact sq_fcY7 _ t

theorem sq_nextOne (n : Nat) : Sq (nextOne (n + 2)) := by
  have h := tri (n / 2)
  simp only [nextOne]
  split <;> simp only [Sq, T_one_e, T_one_o] <;> generalize (n / 2) * (n / 2 - 1) / 2 = A at * <;> grind

theorem sq_nextZ (t n : Nat) : Sq (nextZ t n) := by
  simp only [nextZ]
  split <;> split
  · have h := tri (t / 2); have h' := tri ((n - 24 * (t / 2) - 24) / 2)
    generalize (n - 24 * (t / 2) - 24) / 2 = z at *; generalize t / 2 = j at *
    simp only [Sq, T_cZ10_24]; generalize j * (j - 1) / 2 = A at *; generalize z * (z - 1) / 2 = B at *; grind
  · have h := tri (t / 2); have h' := tri ((n - 24 * (t / 2) - 25) / 2)
    generalize (n - 24 * (t / 2) - 25) / 2 = z at *; generalize t / 2 = j at *
    simp only [Sq, T_cZ11_25]; generalize j * (j - 1) / 2 = A at *; generalize z * (z - 1) / 2 = B at *; grind
  · have h := tri (t / 2 - 1); have h' := tri ((n - 24 * (t / 2 - 1) - 36) / 2)
    generalize (n - 24 * (t / 2 - 1) - 36) / 2 = z at *; generalize t / 2 - 1 = j at *
    simp only [Sq, T_cZ20_36]; generalize j * (j - 1) / 2 = A at *; generalize z * (z - 1) / 2 = B at *; grind
  · have h := tri (t / 2 - 1); have h' := tri ((n - 24 * (t / 2 - 1) - 37) / 2)
    generalize (n - 24 * (t / 2 - 1) - 37) / 2 = z at *; generalize t / 2 - 1 = j at *
    simp only [Sq, T_cZ21_37]; generalize j * (j - 1) / 2 = A at *; generalize z * (z - 1) / 2 = B at *; grind

/-- One pass, from a map entry with enough steps. -/
theorem P_next {T : Tail} {n : Nat} {p : Tail × Nat × Nat} (h : next T n = some p) (hs : Sq p) (hP : P T n) : P p.1 p.2.1 := by
  obtain ⟨t, ht, _⟩ := hP
  exact ⟨t + p.2.2, steps_seq trans ht (next_sound T n p.1 p.2.1 p.2.2 h), Nat.le_trans hs (Nat.le_add_left _ _)⟩

theorem rule : Rule W P := by
  intro s q r s' a hr hn hx hP
  cases s with
  | X t =>
    have hq : 1 ≤ q := by simp only [W] at hr hn; omega
    obtain ⟨h₁, h₂, h₃, _⟩ := X_step t q r (by simpa [W] using hr) hq
    have h := P_next (T := .X t) (n := 8 * q + r) rfl (sq_nextX t q r hq) (by simpa [W] using hP)
    have e : (tX t r, ((aX t r : Nat) : Int)) = (s', a) := Option.some.inj hx
    cases e
    rw [h₁, h₂] at h
    exact ⟨_, h, by simp only [W]; push_cast; rfl, by simp only [W]; omega⟩
  | Y t =>
    have hq : 1 ≤ q := by simp only [W] at hr hn; omega
    obtain ⟨h₁, h₂, h₃, _⟩ := Y_step t q r (by simpa [W] using hr) hq
    have h := P_next (T := .Y t) (n := 8 * q + r) rfl (sq_nextY t q r hq) (by simpa [W] using hP)
    have e : (tY t r, ((aY t r : Nat) : Int)) = (s', a) := Option.some.inj hx
    cases e
    rw [h₁, h₂] at h
    exact ⟨_, h, by simp only [W]; push_cast; rfl, by simp only [W]; omega⟩
  | one =>
    simp only [W, Nat.pow_one] at hr hn hx hP ⊢
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [show 2 * (m + 1) + r = 2 * m + r + 2 by omega] at *
    have h := P_next (T := .one) (n := 2 * m + r + 2) rfl (sq_nextOne _) hP
    simp only [nextOne] at h
    split at hx
    · next hr0 =>
      subst hr0
      cases hx
      rw [ite_eq_left (by omega), show (2 * m + 0) / 2 = m by omega] at h
      exact ⟨_, h, by push_cast; omega, by dsimp; omega⟩
    · next hr0 =>
      obtain rfl : r = 1 := by omega
      cases hx
      rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega] at h
      exact ⟨_, h, by push_cast; omega, by dsimp; omega⟩
  | Z t =>
    simp only [W, Nat.pow_one] at hr hn hx hP ⊢
    split at hx
    · cases hx
    · next ht =>
      have e : next (.Z t) (2 * q + r) = some (nextZ t (2 * q + r)) := by
        simp only [next]; exact ite_eq_right (by omega)
      have h := P_next e (sq_nextZ _ _) hP
      simp only [nextZ] at h
      split at hx
      · next hr0 =>
        subst hr0
        cases hx
        split at h <;> rw [ite_eq_left (by omega)] at h <;> exact ⟨_, h, by push_cast; omega, by dsimp; omega⟩
      · next hr0 =>
        obtain rfl : r = 1 := by omega
        cases hx
        split at h <;> rw [ite_eq_right (by omega)] at h <;> exact ⟨_, h, by push_cast; omega, by dsimp; omega⟩

/-- The jumps `ts` from `Ev n T` end with at least `10^e`. -/
def far (e : Nat) (ts : List Nat) (T : Tail) (n : Nat) : Bool := match run W ts T n with
  | some (_, n') => decide (10 ^ e ≤ n')
  | none => false

theorem no_halt_of_far {e E : Nat} (hE : E = e + e) {ts : List Nat} {T : Tail} {n : Nat} (h : far e ts T n = true) (hP : P T n) :
    ∃ c, steps (10 ^ E) init = some c := by
  subst hE
  unfold far at h
  split at h
  · next T' n' hr =>
    obtain ⟨⟨t, ht, hs⟩, _⟩ := run_sound rule _ _ _ _ _ hr hP
    have h₁ := Nat.mul_le_mul (of_decide_eq_true h) (of_decide_eq_true h)
    rw [← Nat.pow_add] at h₁
    exact steps_le trans (show steps (10 ^ (e + e) + (t - 10 ^ (e + e))) init = _ by rw [Nat.add_sub_cancel' (Nat.le_trans h₁ hs)]; exact ht)
  · cases h

/-- After 12 passes the run is at `Ev 138 .one`. -/
theorem P_start : P .one 138 :=
  ⟨_, steps_seq trans init_E (orbit_sound 12 .one 0 .one 138 231968 (by decide +kernel)), by decide +kernel⟩

/-- Twelve jumps of each of the sizes `48 · 2^t`, `t < k`: the number then has about twice as many digits as the last jump reads. -/
def plan (k : Nat) : List Nat := (List.range k).flatMap (List.replicate 12)

end H70770.Far

#print axioms H70770.Far.no_halt_of_far
#print axioms H70770.Far.P_start

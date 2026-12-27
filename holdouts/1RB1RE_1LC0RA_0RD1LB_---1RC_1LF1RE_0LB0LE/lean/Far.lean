import Map
import TM.LeadWalk

/-!
# 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE: many steps of the map at once

The map `f` of `Map.lean` only compares `p` and `r`, so the leading digits of the two numbers decide many steps, which together are one affine map
(`TM/LeadWalk.lean`).  `W p 0 r` with `p, r > N` runs for at least `N²` steps before the next sample (`long_phase`), which turns the last pair into a
number of steps without a halt (`no_halt_of_far`).
-/

set_option autoImplicit false

namespace H107208

open TM

/-- `f` where it is decided by the sign of `p - r`: `p ↦ x`, `r ↦ y`. -/
def lead : LeadWalk.Map Unit where
  c := 2
  hi _ := ((), ⟨1, -1, 0, 4, 0, 2⟩)
  lo _ := ((), ⟨2, 0, -1, 1, 2, -1⟩)

/-- The machine comes from blank tape to `W p 0 r`. -/
def At (_ : Unit) (x y : Int) : Prop := ∃ p r : Nat, x = p ∧ y = r ∧ 1 ≤ r ∧ ∃ n, steps n init = some (W p 0 r)

theorem at_step {p r p' r' : Nat} (hr : 1 ≤ r) {n : Nat} (hn : steps n init = some (W p 0 r)) (hf : f (p, r) = some (p', r')) :
    At () p' r' := by
  obtain ⟨h1, m, _, hm⟩ := (map_step p r hr).1 _ hf
  exact ⟨p', r', rfl, rfl, h1, n + m, steps_seq trans hn hm⟩

theorem rule : LeadWalk.Rule lead At where
  hi := by
    rintro ⟨⟩ x y ⟨p, r, rfl, rfl, hr, n, hn⟩ h
    simp only [lead] at h
    have hf : f (p, r) = some (p - r, 4 * r + 2) := by
      simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have g := at_step hr hn hf
    simp only [lead, LeadWalk.Aff.fst, LeadWalk.Aff.snd]
    rw [show (1 : Int) * p + -1 * r + 0 = ((p - r : Nat) : Int) by omega, show (0 : Int) * p + 4 * r + 2 = ((4 * r + 2 : Nat) : Int) by omega]
    exact g
  lo := by
    rintro ⟨⟩ x y ⟨p, r, rfl, rfl, hr, n, hn⟩ h
    simp only [lead] at h
    have hf : f (p, r) = some (2 * p + 2, r - p - 1) := by
      simp only [f]; rw [ite_eq_left (by omega)]
    have g := at_step hr hn hf
    simp only [lead, LeadWalk.Aff.fst, LeadWalk.Aff.snd]
    rw [show (2 : Int) * p + 0 * r + 2 = ((2 * p + 2 : Nat) : Int) by omega, show (-1 : Int) * p + 1 * r + -1 = ((r - p - 1 : Nat) : Int) by omega]
    exact g

/-- One step of `f` on exact numbers. -/
def one (_ : Unit) (x y : Int) : Option (Unit × Int × Int) :=
  match f (x.toNat, y.toNat) with
  | none => none
  | some (p, r) => some ((), p, r)

theorem one_ok (s : Unit) (x y : Int) (s' : Unit) (x' y' : Int) (h : At s x y) (h1 : one s x y = some (s', x', y')) : At s' x' y' := by
  obtain ⟨p, r, rfl, rfl, hr, n, hn⟩ := h
  simp only [one, Int.toNat_natCast] at h1
  split at h1
  · cases h1
  · next hf => cases h1; exact at_step hr hn hf

/-- `k` sweeps take at least `k²` steps. -/
theorem long_phase (k p q r : Nat) : ∃ n, k * k ≤ n ∧ steps n (W (p + k) q (r + k + 1)) = some (W p (q + 2 * k) (r + 1)) := by
  induction k generalizing q with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, h⟩ := ih (q + 2)
    have h1 : ∃ m, 2 * k + 1 ≤ m ∧ steps m (W (p + (k + 1)) q (r + (k + 1) + 1)) = some (W (p + k) (q + 2) (r + k + 1)) := by
      cases e : r + k with
      | zero =>
        refine ⟨_, ?_, by rw [show p + (k + 1) = p + k + 1 by omega, show r + (k + 1) + 1 = 2 by omega]; exact w1c (p + k) q⟩
        omega
      | succ m =>
        refine ⟨_, ?_, by rw [show p + (k + 1) = p + k + 1 by omega, show r + (k + 1) + 1 = m + 3 by omega]; exact w1 (p + k) q m⟩
        omega
    obtain ⟨m, hm, h1⟩ := h1
    refine ⟨m + n, by rw [Nat.add_mul, Nat.mul_add]; omega, ?_⟩
    rw [show q + 2 * (k + 1) = q + 2 + 2 * k by omega]
    exact steps_seq trans h1 h

/-- Jumps from `(2, 1)` until both numbers have more than `B` binary digits; `10^e` is reached. -/
def far (e B n : Nat) : Bool := match LeadWalk.run lead one B n () 2 1 with
  | none => false
  | some _ => decide (10 ^ e < 2 ^ B)

theorem no_halt_of_far {e E B n : Nat} (hE : E = e + e) (h : far e B n = true) : ∃ c, steps (10 ^ E) init = some c := by
  subst hE
  unfold far at h
  split at h
  · cases h
  next s hr =>
  obtain ⟨s, x, y⟩ := s
  have h := of_decide_eq_true h
  have h0 : At () 2 1 := ⟨2, 1, rfl, rfl, by omega, 27, blank_27⟩
  obtain ⟨⟨p, r, rfl, rfl, hr1, n₀, hn₀⟩, hx, hy⟩ := LeadWalk.run_sound rule one_ok B _ _ _ _ _ _ _ h0 hr
  rw [Int.natAbs_natCast] at hx hy
  generalize hk : 10 ^ e = k at h
  obtain ⟨n, hn, hs⟩ := long_phase k (p - k) 0 (r - k - 1)
  rw [show p - k + k = p by omega, show r - k - 1 + k + 1 = r by omega] at hs
  have hd := steps_seq trans hn₀ hs
  rw [Nat.pow_add, hk]
  rw [show n₀ + n = k * k + (n₀ + n - k * k) by omega] at hd
  exact steps_le trans hd

end H107208

#print axioms H107208.no_halt_of_far

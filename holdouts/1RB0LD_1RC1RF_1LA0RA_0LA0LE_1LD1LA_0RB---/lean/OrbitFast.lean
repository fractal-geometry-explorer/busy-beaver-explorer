import OrbitRun

/-!
# Many macro steps at once

A macro step `(z, y) -> (z', y')` depends on `z` only through `z mod 3`, and three more zeros at the start are four more at
the end (`next_shift`).  So `k` steps depend only on `z mod 3^k` and on `y` (`go_shift`):

    go k (z, y) = some (z', y')   implies   go k (z + 3^k a, y) = some (z' + 4^k a, y').

`fast` makes `16 * 2^t` steps by halving: the first half on `z mod 3^(8 * 2^t)`, then the second half likewise.
`fast_sound` says that it agrees with `go`, and `no_halt_of_fast` gives the time that passing these steps takes (a step
from `z` takes at least `4 (z/3)^2` machine steps).  The long evaluation is in `OrbitLong.lean`.
-/

namespace H141950

open TM

theorem next_shift {z y z' y' : Nat} (h : next z y = some (z', y')) (a : Nat) :
    next (z + 3 * a) y = some (z' + 4 * a, y') := by
  have hq : (z + 3 * a) / 3 = z / 3 + a := by omega
  have hr : (z + 3 * a) % 3 = z % 3 := by omega
  unfold next at h ⊢
  rw [hq, hr]
  split at h
  · next h0 => cases h; rw [ite_eq_left h0]; congr 2; omega
  · next h0 =>
    rw [ite_eq_right h0]
    split at h
    · cases h
    · next hy =>
      rw [ite_eq_right hy]
      split at h
      · next h1 => cases h; rw [ite_eq_left h1]; congr 2; omega
      · next h1 => cases h; rw [ite_eq_right h1]; congr 2; omega

/-- `k` macro steps, front to back. -/
def go : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, z, y => some (z, y)
  | k + 1, z, y =>
    match next z y with
    | some (z', y') => go k z' y'
    | none => none

theorem go_add : ∀ (i j z y : Nat) {z' y' : Nat}, go i z y = some (z', y') → go (i + j) z y = go j z' y'
  | 0, j, z, y, z', y', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | i + 1, j, z, y, z', y', h => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [go] at h ⊢
    split at h
    · next z₁ y₁ h₁ => exact go_add i j z₁ y₁ h
    · cases h

/-- **`k` macro steps see only `z mod 3^k` and `y`.** -/
theorem go_shift : ∀ (k z y a : Nat) {z' y' : Nat}, go k z y = some (z', y') →
    go k (z + 3 ^ k * a) y = some (z' + 4 ^ k * a, y')
  | 0, z, y, a, z', y', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h ⊢
    omega
  | k + 1, z, y, a, z', y', h => by
    simp only [go] at h ⊢
    split at h
    · next z₁ y₁ h₁ =>
      have h₂ := next_shift h₁ (3 ^ k * a)
      rw [show 3 * (3 ^ k * a) = 3 ^ (k + 1) * a by rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc],
        show 4 * (3 ^ k * a) = 3 ^ k * (4 * a) by rw [Nat.mul_left_comm]] at h₂
      rw [h₂]
      have h₃ := go_shift k z₁ y₁ (4 * a) h
      rw [show 4 ^ (k + 1) * a = 4 ^ k * (4 * a) by rw [Nat.pow_succ, Nat.mul_assoc]]
      exact h₃
    · cases h

/-- The steps of `go` are steps of the machine. -/
theorem go_reach : ∀ (k z y : Nat) {z' y' : Nat}, go k z y = some (z', y') →
    ∃ n, steps n (C z y) = some (C z' y')
  | 0, z, y, z', y', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl⟩
  | k + 1, z, y, z', y', h => by
    simp only [go] at h
    split at h
    · next z₁ y₁ h₁ =>
      obtain ⟨n, hn⟩ := go_reach k z₁ y₁ h
      exact ⟨_, steps_seq trans (next_sound h₁) hn⟩
    · cases h

/-- `go` from `(0, 0)` is the orbit `orb` of `Reduce.lean`. -/
theorem go_orb : ∀ (k n z y : Nat) {z' y' : Nat}, orb n = some (z, y) → go k z y = some (z', y') →
    orb (n + k) = some (z', y')
  | 0, n, z, y, z', y', h0, h => h0.trans h
  | k + 1, n, z, y, z', y', h0, h => by
    simp only [go] at h
    split at h
    · next z₁ y₁ hz =>
      have h1 : orb (n + 1) = some (z₁, y₁) := by simp only [orb, h0, Option.bind_some, hz]
      have h2 := go_orb k (n + 1) z₁ y₁ h1 h
      rwa [show n + (k + 1) = n + 1 + k by omega]
    · cases h

/-! ## Halving -/

/-- Do `g`, which makes `s` steps, on `z` reduced mod `3^s`, and put the rest back on. -/
@[inline] def low (g : Nat → Nat → Option (Nat × Nat)) (s z y : Nat) : Option (Nat × Nat) :=
  let p := 3 ^ s
  match g (z % p) y with
  | some (z', y') => some (z' + (z / p) <<< (2 * s), y')
  | none => none

/-- `16 * 2^t` steps. -/
def fast : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, z, y => go 16 z y
  | t + 1, z, y =>
    match low (fast t) (16 * 2 ^ t) z y with
    | some (z', y') => low (fast t) (16 * 2 ^ t) z' y'
    | none => none

theorem low_sound {s : Nat} {g : Nat → Nat → Option (Nat × Nat)}
    (hg : ∀ z y z' y', g z y = some (z', y') → go s z y = some (z', y')) {z y z' y' : Nat}
    (h : low g s z y = some (z', y')) : go s z y = some (z', y') := by
  simp only [low] at h
  split at h
  · next z₁ y₁ hl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h₁ := go_shift s _ y (z / 3 ^ s) (hg _ _ _ _ hl)
    rw [Nat.mod_add_div] at h₁
    rw [h₁, Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (z / 3 ^ s)]
  · cases h

/-- **`fast` makes `16 * 2^t` macro steps.** -/
theorem fast_sound : ∀ (t z y z' y' : Nat), fast t z y = some (z', y') → go (16 * 2 ^ t) z y = some (z', y')
  | 0, _, _, _, _, h => h
  | t + 1, z, y, z', y', h => by
    simp only [fast] at h
    split at h
    · next z₁ y₁ hl =>
      have h₁ := low_sound (fast_sound t) hl
      have h₂ := low_sound (fast_sound t) h
      rw [show 16 * 2 ^ (t + 1) = 16 * 2 ^ t + 16 * 2 ^ t by rw [Nat.pow_succ]; omega, go_add _ _ z y h₁]
      exact h₂
    · cases h

/-- `16 * 2^t` steps from `(0, 0)` are passed with `y > 0`, and the sweeps of the next one take at least `N` steps. -/
def passes (t N : Nat) : Bool :=
  match fast t 0 0 with
  | some (z, _) => let k := z / 3; decide (N ≤ 4 * (k * k))
  | none => false

theorem no_halt_of_fast {t N : Nat} (h : passes t N = true) :
    orb (16 * 2 ^ t) ≠ none ∧ ∃ c, steps N init = some c := by
  unfold passes at h
  split at h
  · next z y hf =>
    have hN := of_decide_eq_true h
    have h₁ := fast_sound t 0 0 z y hf
    refine ⟨?_, ?_⟩
    · have := go_orb _ 0 0 0 rfl h₁
      rw [Nat.zero_add] at this
      rw [this]
      exact fun h => by cases h
    · obtain ⟨n, hn⟩ := go_reach _ 0 0 h₁
      have hs := sweeps (z / 3) 0 (z % 3) (tl y)
      rw [Nat.mod_add_div] at hs
      have hc := scost_eq 0 (z / 3)
      have h₂ := steps_seq trans (steps_seq trans init_wall hn) hs
      obtain ⟨r, hr⟩ : ∃ r, 7 + n + scost 0 (z / 3) = N + r := ⟨7 + n + scost 0 (z / 3) - N, by omega⟩
      rw [hr] at h₂
      exact TM.steps_le trans h₂
  · cases h

/-- 2,048 macro steps by the kernel: no halt in the first `10^500` steps. -/
theorem no_halt_kernel : ∃ c, steps (10 ^ 500) init = some c :=
  (no_halt_of_fast (t := 7) (by decide +kernel)).2

end H141950

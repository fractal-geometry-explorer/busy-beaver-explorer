import Orbit

/-!
# Many E-steps at once

An E-step takes the gap `m` to `m'` and the counter `a` to `a'`; what it does depends on `m` only through `m mod 3`, and three
more zeros at the start are four more at the end (`nxt_shift`).  So `k` steps depend only on `m mod 3^k` and `a` (`go_shift`):

    go k a m = some (a', m')   implies   go k a (m + 3^k b) = some (a', m' + 4^k b).

`fast` makes `16 * 2^t` steps by halving: the first half on `m` reduced mod `3^(8 * 2^t)`, then the second half likewise.
`fast_sound` says that it agrees with `go`, and `no_halt_of_fast` gives the time that passing these steps takes (a step with
gap `m` takes at least `4 (m/3)^2` machine steps).  The long evaluation is in `MapLong.lean`.
-/

namespace H48788

open TM

/-- One E-step on (counter, gap), where the map applies. -/
def nxt (a m : Nat) : Option (Nat × Nat) :=
  if a = 0 ∨ m < 2 then none
  else if m % 3 = 0 then some (a + 6, 4 * (m / 3) + 4)
  else if m % 3 = 1 then some (a - 1, 4 * (m / 3) + 7)
  else some (a + 4, 4 * (m / 3) + 4)

theorem nxt_emap {a m a' m' : Nat} (h : nxt a m = some (a', m')) :
    1 ≤ a ∧ 2 ≤ m ∧ (emap a m).1 = a' ∧ (emap a m).2.1 = m' := by
  unfold nxt at h
  split at h
  · cases h
  · next h0 =>
    refine ⟨by omega, by omega, ?_⟩
    unfold emap
    split at h
    · next h1 => cases h; simp only [h1, ite_true, and_self]
    · next h1 =>
      split at h
      · next h2 => cases h; rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨rfl, rfl⟩
      · next h2 => cases h; simp only [h1, h2, ite_false, and_self]

theorem emap_time (a m : Nat) : 4 * ((m / 3) * (m / 3)) ≤ (emap a m).2.2 := by
  have e : 4 * (m / 3) * (m / 3) = 4 * ((m / 3) * (m / 3)) := Nat.mul_assoc _ _ _
  unfold emap
  split
  · simp only; omega
  · split <;> (simp only; omega)

theorem nxt_shift {a m a' m' : Nat} (hm : 2 ≤ m) (h : nxt a m = some (a', m')) (b : Nat) :
    nxt a (m + 3 * b) = some (a', m' + 4 * b) := by
  have hq : (m + 3 * b) / 3 = m / 3 + b := by omega
  have hr : (m + 3 * b) % 3 = m % 3 := by omega
  unfold nxt at h ⊢
  rw [hq, hr]
  split at h
  · cases h
  · next h0 =>
    rw [ite_eq_right (by omega : ¬ (a = 0 ∨ m + 3 * b < 2))]
    split at h
    · next h1 => cases h; rw [ite_eq_left h1]; congr 2; omega
    · next h1 =>
      rw [ite_eq_right h1]
      split at h
      · next h2 => cases h; rw [ite_eq_left h2]; congr 2; omega
      · next h2 => cases h; rw [ite_eq_right h2]; congr 2; omega

theorem nxt_ge {a m a' m' : Nat} (h : nxt a m = some (a', m')) : 2 ≤ m' := by
  unfold nxt at h
  split at h
  · cases h
  · split at h
    · cases h; omega
    · split at h <;> (cases h; omega)

/-- `k` E-steps, front to back. -/
def go : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, m => some (a, m)
  | k + 1, a, m =>
    match nxt a m with
    | some (a', m') => go k a' m'
    | none => none

theorem go_add : ∀ (i j a m : Nat) {a' m' : Nat}, go i a m = some (a', m') → go (i + j) a m = go j a' m'
  | 0, j, a, m, a', m', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | i + 1, j, a, m, a', m', h => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [go] at h ⊢
    split at h
    · next a₁ m₁ h₁ => exact go_add i j a₁ m₁ h
    · cases h

theorem go_ge : ∀ (k a m : Nat) {a' m' : Nat}, 2 ≤ m → go k a m = some (a', m') → 2 ≤ m'
  | 0, a, m, a', m', hm, h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | k + 1, a, m, a', m', hm, h => by
    simp only [go] at h
    split at h
    · next a₁ m₁ h₁ => exact go_ge k a₁ m₁ (nxt_ge h₁) h
    · cases h

/-- **`k` E-steps see only `m mod 3^k` and `a`.** -/
theorem go_shift : ∀ (k a m b : Nat) {a' m' : Nat}, 2 ≤ m → go k a m = some (a', m') →
    go k a (m + 3 ^ k * b) = some (a', m' + 4 ^ k * b)
  | 0, a, m, b, a', m', _, h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h ⊢
    omega
  | k + 1, a, m, b, a', m', hm, h => by
    simp only [go] at h ⊢
    split at h
    · next a₁ m₁ h₁ =>
      have h₂ := nxt_shift hm h₁ (3 ^ k * b)
      rw [show 3 * (3 ^ k * b) = 3 ^ (k + 1) * b by rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc],
        show 4 * (3 ^ k * b) = 3 ^ k * (4 * b) by rw [Nat.mul_left_comm]] at h₂
      rw [h₂]
      have h₃ := go_shift k a₁ m₁ (4 * b) (nxt_ge h₁) h
      rw [show 4 ^ (k + 1) * b = 4 ^ k * (4 * b) by rw [Nat.pow_succ, Nat.mul_assoc]]
      exact h₃
    · cases h

/-- The steps of `go` are steps of the machine. -/
theorem go_reach : ∀ (k a m : Nat) {a' m' : Nat}, go k a m = some (a', m') →
    ∃ n, steps n (Ecfg a m) = some (Ecfg a' m')
  | 0, a, m, a', m', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl⟩
  | k + 1, a, m, a', m', h => by
    simp only [go] at h
    split at h
    · next a₁ m₁ h₁ =>
      obtain ⟨n, hn⟩ := go_reach k a₁ m₁ h
      obtain ⟨ha, hm, e1, e2⟩ := nxt_emap h₁
      have h₂ := emap_sound a m ha hm
      rw [e1, e2] at h₂
      exact ⟨_, steps_seq trans h₂ hn⟩
    · cases h

/-! ## Halving -/

/-- Do `g`, which makes `s` steps, on `m` reduced mod `3^s`, and put the rest back on. -/
@[inline] def low (g : Nat → Nat → Option (Nat × Nat)) (s a m : Nat) : Option (Nat × Nat) :=
  let p := 3 ^ s
  match g a (2 + (m - 2) % p) with
  | some (a', m') => some (a', m' + ((m - 2) / p) <<< (2 * s))
  | none => none

/-- `16 * 2^t` steps. -/
def fast : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, m => go 16 a m
  | t + 1, a, m =>
    match low (fast t) (16 * 2 ^ t) a m with
    | some (a', m') => low (fast t) (16 * 2 ^ t) a' m'
    | none => none

theorem low_sound {s : Nat} {g : Nat → Nat → Option (Nat × Nat)}
    (hg : ∀ a m a' m', 2 ≤ m → g a m = some (a', m') → go s a m = some (a', m')) {a m a' m' : Nat} (hm : 2 ≤ m)
    (h : low g s a m = some (a', m')) : go s a m = some (a', m') := by
  simp only [low] at h
  split at h
  · next a₁ m₁ hl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h₁ := go_shift s a _ ((m - 2) / 3 ^ s) (by omega) (hg _ _ _ _ (by omega) hl)
    rw [Nat.add_assoc, Nat.mod_add_div, show 2 + (m - 2) = m by omega] at h₁
    rw [h₁, Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm ((m - 2) / 3 ^ s)]
  · cases h

/-- **`fast` makes `16 * 2^t` E-steps.** -/
theorem fast_sound : ∀ (t a m a' m' : Nat), 2 ≤ m → fast t a m = some (a', m') → go (16 * 2 ^ t) a m = some (a', m')
  | 0, _, _, _, _, _, h => h
  | t + 1, a, m, a', m', hm, h => by
    simp only [fast] at h
    split at h
    · next a₁ m₁ hl =>
      have h₁ := low_sound (fast_sound t) hm hl
      have h₂ := low_sound (fast_sound t) (go_ge _ _ _ hm h₁) h
      rw [show 16 * 2 ^ (t + 1) = 16 * 2 ^ t + 16 * 2 ^ t by rw [Nat.pow_succ]; omega, go_add _ _ a m h₁]
      exact h₂
    · cases h

/-- `16 * 2^t` steps from `(4, 124)` are passed, the counter is still positive, and the next step takes at least `N` steps. -/
def passes (t N : Nat) : Bool :=
  match fast t 4 124 with
  | some (a, m) => let k := m / 3; decide (1 ≤ a) && decide (N ≤ 4 * (k * k))
  | none => false

theorem no_halt_of_fast {t N : Nat} (h : passes t N = true) :
    (∃ a m, go (16 * 2 ^ t) 4 124 = some (a, m) ∧ 1 ≤ a) ∧ ∃ c, steps N init = some c := by
  unfold passes at h
  split at h
  · next a m hf =>
    rw [Bool.and_eq_true] at h
    have ha := of_decide_eq_true h.1
    have hN := of_decide_eq_true h.2
    have h₁ := fast_sound t 4 124 a m (by decide) hf
    refine ⟨⟨a, m, h₁, ha⟩, ?_⟩
    obtain ⟨n, hn⟩ := go_reach _ 4 124 h₁
    have hs := emap_sound a m ha (go_ge _ _ _ (by decide) h₁)
    have ht := emap_time a m
    have h₂ := steps_seq trans (steps_seq trans blank_reaches_E hn) hs
    obtain ⟨r, hr⟩ : ∃ r, 9008 + n + (emap a m).2.2 = N + r := ⟨9008 + n + (emap a m).2.2 - N, by omega⟩
    rw [hr] at h₂
    exact TM.steps_le trans h₂
  · cases h

/-- 2,048 E-steps by the kernel: no halt in the first `10^500` steps. -/
theorem no_halt_kernel_fast : ∃ c, steps (10 ^ 500) init = some c :=
  (no_halt_of_fast (t := 7) (by decide +kernel)).2

end H48788

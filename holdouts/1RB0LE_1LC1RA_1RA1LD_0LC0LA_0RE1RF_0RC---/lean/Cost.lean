import DMMap

/-!
# DeepMind's map with exact step counts

`DMMap.lean` proves that every clause of DeepMind's `next` is a run of the machine, without counting its steps.
Every rule of `DMRules.lean` has an exact step count, so each clause has one too (`scost`, `cost_step`); for the
clauses with `k = 0` and `k + 1` cases the two counts are one linear formula.  The sweep
`C (m + 3) k (b + 1) → C m (k + 2) b` takes `6k + 9` steps, so `j` sweeps in a row take `6kj + 6j² + 3j`
(`sweepC`).

`go` runs the orbit from `start`, doing every run of sweeps at once and the other clauses one at a time, and adds up
the counts; `runs_of_go` turns the total into a run of the machine from blank tape (2 steps to `C 0 0 2`).  Kernel
only; the long run is in `Long.lean`.
-/

set_option autoImplicit false

namespace H9516

open TM DM

theorem landC {c c' d : Config} {n : Nat} {s : State} (h : steps n c = some c') (e₁ : d = c := by enc_rfl)
    (e₂ : c' = enc s := by enc_rfl) : steps n d = some (enc s) := by
  subst e₁; rw [h, e₂]

/-- The number of steps of a clause of `next` (meaningless where `next` stops). -/
def scost : State → Nat
  | .C _ k 0 => 4 * k + 3
  | .C 0 k 1 => 4 * k + 7
  | .C 0 k (_ + 2) => 4 * k + 8
  | .C 1 0 (_ + 1) => 4
  | .C 1 (k + 1) 1 => 4 * k + 37
  | .C 1 (k + 1) (_ + 2) => 4 * k + 38
  | .C 2 0 1 => 8
  | .C 2 0 (_ + 2) => 0
  | .C 2 1 (_ + 1) => 10
  | .C 2 (k + 2) 1 => 4 * k + 25
  | .C 2 (k + 2) (_ + 2) => 4 * k + 26
  | .C (_ + 3) k (_ + 1) => 6 * k + 9

set_option maxHeartbeats 4000000 in
/-- Every clause of `next` takes exactly `scost` steps. -/
theorem cost_step : ∀ s s', next s = some s' → steps (scost s) (enc s) = some (enc s')
  | .C m k 0, s', h => by
    have e : next (.C m k 0) = some (.C (m + 1) 0 (2 * k + 2)) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r0_C k m)
  | .C 0 k 1, s', h => by
    have e : next (.C 0 k 1) = some (.C (2 * k + 3) 0 2) := by first | rfl | simp only [next]
    rw [e] at h; cases h
    simp only [scost]
    match k with
    | 0 => exact landC r1_C_0
    | k + 1 => exact steps_congr trans (by omega) (landC (r1_C_1 k))
  | .C 0 k (b + 2), s', h => by
    have e : next (.C 0 k (b + 2)) = some (.C (2 * k + 2) 1 b) := by first | rfl | simp only [next]
    rw [e] at h; cases h
    simp only [scost]
    match k with
    | 0 => exact landC (r2_C_0 b)
    | k + 1 => exact steps_congr trans (by omega) (landC (r2_C_1 b k))
  | .C 1 0 (b + 1), s', h => by
    have e : next (.C 1 0 (b + 1)) = some (.C 0 0 (b + 3)) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r3_C b)
  | .C 1 (k + 1) 1, s', h => by
    have e : next (.C 1 (k + 1) 1) = some (.C (2 * k + 7) 0 2) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r4_C k)
  | .C 1 (k + 1) (b + 2), s', h => by
    have e : next (.C 1 (k + 1) (b + 2)) = some (.C (2 * k + 6) 1 b) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r5_C b k)
  | .C 2 0 1, s', h => by
    have e : next (.C 2 0 1) = some (.C 0 1 0) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC r6_C
  | .C 2 0 (u + 2), s', h => by
    have e : next (.C 2 0 (u + 2)) = none := by first | rfl | simp only [next]
    rw [e] at h; cases h
  | .C 2 1 (b + 1), s', h => by
    have e : next (.C 2 1 (b + 1)) = some (.C 0 1 (b + 1)) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r8_C b)
  | .C 2 (k + 2) 1, s', h => by
    have e : next (.C 2 (k + 2) 1) = some (.C (2 * k + 7) 0 2) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r9_C k)
  | .C 2 (k + 2) (b + 2), s', h => by
    have e : next (.C 2 (k + 2) (b + 2)) = some (.C (2 * k + 6) 1 b) := by first | rfl | simp only [next]
    rw [e] at h; cases h; simp only [scost]; exact landC (r10_C b k)
  | .C (m + 3) k (b + 1), s', h => by
    have e : next (.C (m + 3) k (b + 1)) = some (.C m (k + 2) b) := by first | rfl | simp only [next]
    rw [e] at h; cases h
    simp only [scost]
    match k with
    | 0 => exact landC (r11_C_0 b m)
    | k + 1 => exact steps_congr trans (by omega) (landC (r11_C_1 b k m))

/-- One sweep. -/
theorem sweep1C (m k b : Nat) : steps (6 * k + 9) (enc (.C (m + 3) k (b + 1))) = some (enc (.C m (k + 2) b)) := by
  have h := cost_step (.C (m + 3) k (b + 1)) (.C m (k + 2) b) (by first | rfl | simp only [next])
  simp only [scost] at h
  exact h

/-- `j` sweeps in a row. -/
theorem sweepC (j m k b : Nat) :
    steps (6 * k * j + 6 * j * j + 3 * j) (enc (.C (m + 3 * j) k (b + j))) = some (enc (.C m (k + 2 * j) b)) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    have h₁ := sweep1C (m + 3 * j) k (b + j)
    rw [show m + 3 * j + 3 = m + 3 * (j + 1) by omega, show b + j + 1 = b + (j + 1) by omega] at h₁
    have h₂ := ih (k + 2)
    rw [show k + 2 + 2 * j = k + 2 * (j + 1) by omega] at h₂
    refine steps_congr trans ?_ (steps_seq trans h₁ h₂)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-! ## Adding up the counts -/

/-- `fuel` moves from `C m k b` (a whole run of sweeps, or one other clause), adding the counts to `T`; `0` if the
map stops. -/
def go : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, T => T
  | fuel + 1, m, k, b, T =>
    if 3 ≤ m ∧ 1 ≤ b then
      go fuel (m - 3 * min (m / 3) b) (k + 2 * min (m / 3) b) (b - min (m / 3) b)
        (T + (6 * k * min (m / 3) b + 6 * min (m / 3) b * min (m / 3) b + 3 * min (m / 3) b))
    else match next (.C m k b) with
      | some (.C m' k' b') => go fuel m' k' b' (T + scost (.C m k b))
      | none => 0

theorem go_sound : ∀ fuel m k b T, 0 < go fuel m k b T →
    ∃ n d, go fuel m k b T = T + n ∧ steps n (enc (.C m k b)) = some d := by
  intro fuel
  induction fuel with
  | zero => intro m k b T _; exact ⟨0, _, rfl, rfl⟩
  | succ fuel ih =>
    intro m k b T h
    unfold go at h ⊢
    by_cases hs : 3 ≤ m ∧ 1 ≤ b
    · simp only [hs, and_self, ↓reduceIte] at h ⊢
      obtain ⟨n, d, hn, hr⟩ := ih _ _ _ _ h
      refine ⟨(6 * k * min (m / 3) b + 6 * min (m / 3) b * min (m / 3) b + 3 * min (m / 3) b) + n, d,
        by rw [hn, Nat.add_assoc], ?_⟩
      have hw := sweepC (min (m / 3) b) (m - 3 * min (m / 3) b) k (b - min (m / 3) b)
      rw [show m - 3 * min (m / 3) b + 3 * min (m / 3) b = m by omega,
        show b - min (m / 3) b + min (m / 3) b = b by omega] at hw
      exact steps_seq trans hw hr
    · simp only [hs, ↓reduceIte] at h ⊢
      cases e : next (.C m k b) with
      | none => rw [e] at h; simp only at h; omega
      | some s =>
        obtain ⟨m', k', b'⟩ := s
        rw [e] at h
        simp only at h ⊢
        obtain ⟨n, d, hn, hr⟩ := ih _ _ _ _ h
        exact ⟨scost (.C m k b) + n, d, by rw [hn]; omega, steps_seq trans (cost_step _ _ e) hr⟩

theorem init_C : steps 2 init = some (enc (.C 0 0 2)) := landC blank_start

/-- If `fuel` moves from blank tape add up to at least `B` steps, the machine runs `B` steps without halting. -/
theorem runs_of_go {fuel B : Nat} (h : decide (B ≤ go fuel 0 0 2 2) = true) : ∃ d, steps B init = some d := by
  simp only [decide_eq_true_eq] at h
  rcases Nat.eq_zero_or_pos (go fuel 0 0 2 2) with h0 | hp
  · exact ⟨init, by rw [show B = 0 by omega]; rfl⟩
  obtain ⟨n, d, hn, hs⟩ := go_sound fuel 0 0 2 2 hp
  have h2 := steps_seq trans init_C hs
  obtain ⟨e, he⟩ : ∃ e, 2 + n = B + e := ⟨2 + n - B, by omega⟩
  rw [he] at h2
  exact steps_le trans h2

set_option maxRecDepth 100000 in
/-- Check: 300 moves pass 900,000 steps (kernel). -/
theorem no_halt_kernel : ∃ d, steps 900000 init = some d := runs_of_go (fuel := 300) (by decide)

end H9516

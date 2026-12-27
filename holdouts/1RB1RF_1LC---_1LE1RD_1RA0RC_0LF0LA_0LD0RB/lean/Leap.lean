import Map

/-!
# The left-end map in leaps, and the one way into the halt

`Map.lean` proves that the machine halts from blank tape iff the orbit of `D(3, 0)` under `emap` ends.  Here:

* `halts_iff_seven`: **the only way into the halting row is a doubling in D that leaves one pair**: the machine halts iff
  the orbit reaches some `D(n, k)` with `n` odd and `2k = n + 7`.
* `weight`: a doubling or a failed doubling changes `W = n + 2k` by at most 6.  So `x = n / W` moves by
  `x -> 2x mod 1`, up to a small drift: while `n` is odd, an epoch reads the binary digits of `x`, one a step.
  In `D` a digit 0 (doubling) stays in `D`, a digit 1 (failed doubling) goes to `A`; in `A` a digit 1 goes back to `D`
  and a digit 0 ends the epoch.
* `dbl`: `i` doublings in `D` in closed form.  An epoch starts at `D(3, k)` or `D(1, k)`, with `x` close to 0, so
  almost all its steps are doublings; `drains`: a run of drain steps in closed form.
* `leap`: `emap` with these two runs done at once.  `leap_spec`: a leap is one or more steps of `emap`, also when it ends
  in the halting row.  `halts_iff_leap`: the machine halts iff the orbit of `D(3, 0)` under `leap` ends.
* `drain_long`: draining `k` pairs takes at least `6 k^2` steps; `no_halt_of_leaps`: the time that `N` leaps give.
-/

namespace H132148

open TM

/-! ## The one way in -/

/-- An all-ones state on the orbit has at least three ones. -/
theorem orbit_ones (i : Nat) : ∀ s n k, orbit i = some (s, n, k) → k = 0 → 3 ≤ n := by
  cases i with
  | zero => intro s n k h _; cases h; omega
  | succ i =>
    intro s n k h hk
    simp only [orbit] at h
    cases e : orbit i with
    | none => rw [e] at h; cases h
    | some x =>
      obtain ⟨s', n', k'⟩ := x
      rw [e] at h
      simp only [Option.bind_some, emap] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)

/-- **The machine halts iff the orbit reaches `D(n, k)` with `n` odd and `2k = n + 7`**: a doubling that leaves
exactly one pair. -/
theorem halts_iff_seven : HaltsFromBlank ↔ ∃ i n k, orbit i = some (.D, n, k) ∧ n % 2 = 1 ∧ 2 * k = n + 7 := by
  rw [halts_iff_state]
  constructor
  · rintro ⟨i, s, n, h, hn⟩
    cases i with
    | zero => cases h
    | succ i =>
      simp only [orbit] at h
      cases e : orbit i with
      | none => rw [e] at h; cases h
      | some x =>
        obtain ⟨s', n', k'⟩ := x
        have h3 := orbit_ones i s' n' k' e
        rw [e] at h
        refine ⟨i, n', k', ?_⟩
        rw [e]
        simp only [Option.bind_some, emap] at h
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h
             cases s' <;> (try simp only [dc] at h) <;> omega)
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h
             cases s' <;> (try simp only [dc] at h)
             · omega
             · exact ⟨rfl, by omega, by omega⟩)
  · rintro ⟨i, n, k, h, hn, hk⟩
    refine ⟨i + 1, .D, 2 * n + 7, ?_, by omega⟩
    simp only [orbit, h, Option.bind_some]
    emap_tac

/-- Steps with `n` odd and `k ≥ 2` change `n + 2k` by 1, 2 or 6, or end in an all-ones state. -/
theorem weight {s s' : Sd} {n k n' k' : Nat} (hn : n % 2 = 1) (hk : 2 ≤ k) (h : emap (s, n, k) = some (s', n', k')) :
    k' = 0 ∨ n + 2 * k < n' + 2 * k' ∧ n' + 2 * k' ≤ n + 2 * k + 6 := by
  simp only [emap] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; cases s <;> (try simp only [dc] at h) <;> omega)

/-! ## Many steps -/

/-- `i` steps of the map. -/
def iter : Nat → Sd × Nat × Nat → Option (Sd × Nat × Nat)
  | 0, x => some x
  | i + 1, x => (emap x).bind (iter i)

theorem iter_add (i j : Nat) : ∀ x y, iter i x = some y → iter (i + j) x = iter j y := by
  induction i with
  | zero => intro x y h; cases h; rw [Nat.zero_add]
  | succ i ih =>
    intro x y h
    rw [show i + 1 + j = i + j + 1 by omega]
    simp only [iter] at h ⊢
    cases e : emap x with
    | none => rw [e] at h; cases h
    | some z => rw [e] at h; exact ih z y h

theorem iter_one (x : Sd × Nat × Nat) : iter 1 x = emap x := by
  simp only [iter]; cases emap x <;> rfl

theorem orbit_add (a i : Nat) : ∀ x, orbit a = some x → orbit (a + i) = iter i x := by
  induction i with
  | zero => intro x h; exact h
  | succ i ih =>
    intro x h
    rw [show a + (i + 1) = a + i + 1 by omega]
    simp only [orbit]
    rw [ih x h]
    cases e : iter i x with
    | none =>
      cases e' : iter (i + 1) x with
      | none => rfl
      | some y =>
        exfalso
        clear ih h
        induction i generalizing x with
        | zero => cases e
        | succ i ih =>
          simp only [iter] at e
          rw [show i + 1 + 1 = (i + 1) + 1 from rfl, iter] at e'
          cases ez : emap x with
          | none => rw [ez] at e'; cases e'
          | some z => rw [ez] at e e'; exact ih z e e'
    | some y => rw [iter_add i 1 x y e, iter_one]; rfl

/-- `i` doublings in `D`, with `n = 2h - 7`, as long as the pairs last. -/
theorem dbl (h : Nat) (hh : 4 ≤ h) (i : Nat) : ∀ k, 2 ^ i * h ≤ k + h →
    iter i (.D, 2 * h - 7, k) = some (.D, 2 * (2 ^ i * h) - 7, k + h + i - 2 ^ i * h) := by
  induction i with
  | zero => intro k _; simp only [iter, Nat.pow_zero, Nat.one_mul, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  | succ i ih =>
    intro k hk
    have e : 2 ^ (i + 1) * h = 2 * (2 ^ i * h) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
    rw [e] at hk
    have hp : h ≤ 2 ^ i * h := Nat.le_mul_of_pos_left h (Nat.two_pow_pos i)
    have h1 := ih k (by omega)
    rw [iter_add i 1 _ _ h1, iter_one, e]
    generalize 2 ^ i * h = B at *
    emap_tac

/-- `j` drain steps. -/
def othn (j : Nat) (s : Sd) : Sd := if j % 2 = 0 then s else oth s

theorem othn_succ (j : Nat) (s : Sd) : othn (j + 1) s = othn j (oth s) := by
  unfold othn
  by_cases h : j % 2 = 0
  · rw [ite_f (by omega), ite_t h]
  · rw [ite_t (by omega), ite_f h]; cases s <;> rfl

theorem drains (j : Nat) : ∀ s n k, n % 2 = 0 → iter j (s, n, k + 1 + j) = some (othn j s, n + 4 * j, k + 1) := by
  induction j with
  | zero => intro s n k _; rfl
  | succ j ih =>
    intro s n k hn
    have h1 : emap (s, n, k + 1 + (j + 1)) = some (oth s, n + 4, k + 1 + j) := by emap_tac
    simp only [iter, h1, Option.bind_some]
    rw [ih (oth s) (n + 4) k (by omega), othn_succ]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]; omega

/-! ## Leaps -/

/-- How many doublings are certainly possible from `D(2h - 7, k)`. -/
def safe (h k : Nat) : Nat := (k + h).log2 - h.log2 - 1

theorem safe_ok {h k : Nat} (hh : 4 ≤ h) : 2 ^ safe h k * h ≤ k + h := by
  unfold safe
  have h1 : h < 2 ^ (h.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (k + h).log2 ≤ k + h := Nat.log2_self_le (by omega)
  by_cases hs : (k + h).log2 ≤ h.log2 + 1
  · rw [show (k + h).log2 - h.log2 - 1 = 0 by omega, Nat.pow_zero, Nat.one_mul]; omega
  · have h3 : 2 ^ ((k + h).log2 - h.log2 - 1) * h ≤ 2 ^ ((k + h).log2 - h.log2 - 1) * 2 ^ (h.log2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.pow_add, show (k + h).log2 - h.log2 - 1 + (h.log2 + 1) = (k + h).log2 by omega] at h3
    omega

/-- The map with its long runs done at once: a run of drain steps, and the doublings at the start of an epoch. -/
def leap : Sd × Nat × Nat → Option (Sd × Nat × Nat)
  | (s, n, k) =>
    if n % 2 = 0 then
      if 2 ≤ k then some (othn (k - 1) s, n + 4 * (k - 1), 1) else emap (s, n, k)
    else if n ≤ 3 ∧ s = .D ∧ 64 ≤ k then
      let h := (n + 7) / 2
      let i := safe h k
      let b := h <<< i
      some (.D, 2 * b - 7, k + h + i - b)
    else emap (s, n, k)

/-- **A leap is one or more steps of the map**, halting included. -/
theorem leap_spec (x : Sd × Nat × Nat) : ∃ i, 1 ≤ i ∧ iter i x = leap x := by
  obtain ⟨s, n, k⟩ := x
  unfold leap
  simp only
  by_cases hn : n % 2 = 0
  · rw [ite_t hn]
    by_cases hk : 2 ≤ k
    · rw [ite_t hk]
      have := drains (k - 1) s n 0 hn
      rw [show 0 + 1 + (k - 1) = k by omega] at this
      exact ⟨k - 1, by omega, this⟩
    · rw [ite_f hk]; exact ⟨1, Nat.le_refl 1, iter_one _⟩
  · rw [ite_f hn]
    by_cases hd : n ≤ 3 ∧ s = .D ∧ 64 ≤ k
    · rw [ite_t hd]
      obtain ⟨h3, rfl, hk⟩ := hd
      have hh : 4 ≤ (n + 7) / 2 := by omega
      have h5 : (n + 7) / 2 ≤ 5 := by omega
      have := dbl ((n + 7) / 2) hh (safe ((n + 7) / 2) k) k (safe_ok hh)
      rw [show 2 * ((n + 7) / 2) - 7 = n by omega] at this
      refine ⟨safe ((n + 7) / 2) k, ?_, ?_⟩
      · have h1 : 6 ≤ (k + (n + 7) / 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
        have h2 : ((n + 7) / 2).log2 < 3 := (Nat.log2_lt (by omega)).mpr (by omega)
        unfold safe; omega
      · rw [this, Nat.shiftLeft_eq, Nat.mul_comm ((n + 7) / 2)]
    · rw [ite_f hd]; exact ⟨1, Nat.le_refl 1, iter_one _⟩

/-- `N` leaps. -/
def leaps : Nat → Sd × Nat × Nat → Option (Sd × Nat × Nat)
  | 0, x => some x
  | N + 1, x =>
    match leap x with
    | some y => leaps N y
    | none => none

theorem orbit_ended {a : Nat} (h : orbit a = none) (m : Nat) : orbit (a + m) = none := by
  induction m with
  | zero => exact h
  | succ m ih => rw [← Nat.add_assoc]; simp only [orbit, ih, Option.bind_none]

theorem leaps_orbit : ∀ N a x, orbit a = some x → ∃ b, a + N ≤ b ∧ orbit b = leaps N x := by
  intro N
  induction N with
  | zero => intro a x h; exact ⟨a, Nat.le_refl a, h⟩
  | succ N ih =>
    intro a x h
    obtain ⟨i, hi, hl⟩ := leap_spec x
    have h1 := orbit_add a i x h
    simp only [leaps]
    cases e : leap x with
    | none => exact ⟨a + i + N, by omega, orbit_ended (by rw [h1, hl, e]) N⟩
    | some y =>
      obtain ⟨b, hb, h2⟩ := ih (a + i) y (by rw [h1, hl, e])
      exact ⟨b, by omega, h2⟩

/-- **The machine halts from blank tape iff the orbit of `D(3, 0)` under the leaps ends.** -/
theorem halts_iff_leap : HaltsFromBlank ↔ ∃ N, leaps N (.D, 3, 0) = none := by
  rw [halts_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨b, hb, h⟩ := leaps_orbit i 0 (.D, 3, 0) rfl
    refine ⟨i, ?_⟩
    rw [← h, show b = i + (b - i) by omega]
    exact orbit_ended hi _
  · rintro ⟨N, hN⟩
    obtain ⟨b, _, h⟩ := leaps_orbit N 0 (.D, 3, 0) rfl
    exact ⟨b, by rw [h, hN]⟩

/-! ## The time -/

/-- Draining `j` pairs takes at least `6 j^2` steps. -/
theorem drain_long (j : Nat) : ∀ s a k, ∃ m, 6 * (a * j) + 6 * (j * j) ≤ m ∧
    ∃ c, steps m (enc (s, 2 * a, k + 1 + j)) = some c := by
  induction j with
  | zero => intro s a k; exact ⟨0, by simp, _, rfl⟩
  | succ j ih =>
    intro s a k
    obtain ⟨m, hm, c, h⟩ := ih (oth s) (a + 2) k
    have h1 : steps (6 * a + 11) (enc (s, 2 * a, k + 1 + (j + 1))) = some (enc (oth s, 2 * (a + 2), k + 1 + j)) := by
      cases s
      · have := rA2 a (k + j)
        rw [show k + j + 2 = k + 1 + (j + 1) by omega, show k + j + 1 = k + 1 + j by omega] at this
        exact this
      · have := rD2 a (k + j)
        rw [show k + j + 2 = k + 1 + (j + 1) by omega, show k + j + 1 = k + 1 + j by omega] at this
        exact this
    refine ⟨6 * a + 11 + m, ?_, c, steps_seq trans h1 h⟩
    have e1 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have e2 : a * (j + 1) = a * j + a := Nat.mul_succ a j
    have e3 : (a + 2) * j = a * j + 2 * j := Nat.add_mul a 2 j
    omega

/-- `N` leaps from blank tape end at the start of a drain that takes at least `T` steps. -/
def passes (N T : Nat) : Bool :=
  match leaps N (.D, 3, 0) with
  | some (_, n, k) => n % 2 == 0 && Nat.ble 1 k && (let j := k - 1; decide (T ≤ 6 * (j * j)))
  | none => false

theorem no_halt_of_leaps {N T : Nat} (h : passes N T = true) :
    (∃ x, leaps N (.D, 3, 0) = some x) ∧ ∃ c, steps T init = some c := by
  unfold passes at h
  split at h
  · next s n k hx =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at h
    obtain ⟨⟨hn, hk⟩, hT⟩ := h
    refine ⟨⟨_, hx⟩, ?_⟩
    obtain ⟨b, _, hb⟩ := leaps_orbit N 0 (.D, 3, 0) rfl
    rw [hx] at hb
    obtain ⟨m, _, hm⟩ := orbit_reach b _ hb
    obtain ⟨m', hm', c, hc⟩ := drain_long (k - 1) s (n / 2) 0
    rw [show 2 * (n / 2) = n by omega, show 0 + 1 + (k - 1) = k by omega] at hc
    have h := steps_seq trans hm hc
    obtain ⟨r, hr⟩ : ∃ r, m + m' = T + r := ⟨m + m' - T, by omega⟩
    rw [hr] at h
    exact TM.steps_le trans h
  · cases h

/-- The first 1,000 leaps do not halt (kernel). -/
theorem leaps_1000 : ∃ x, leaps 1000 (.D, 3, 0) = some x := by
  have h : (leaps 1000 (.D, 3, 0)).isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.mp h

end H132148

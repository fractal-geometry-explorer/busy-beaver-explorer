import Early

/-!
# The map in leaps

`Chain.lean` gives a chain of C steps with s = 0 in closed form (`chain_steps_n`) and `Early.lean` a whole B phase
(`bphase`).  Here both are done at once in a program:

* `leap`: `mstep`, except that a B phase is one leap, and so are the C steps at the start of a round (m = 1 or 3, s = 0),
  as many as the bit lengths show to be safe (`safe`).  A round starts with x much larger than m, so nearly all its
  steps lie in this one chain.
* `leap_spec`: a leap is one or more steps of the map, also when it ends in the halting case.
* `halts_iff_leap`: the machine halts from blank tape iff the orbit of `(7, 1, 0)` under the leaps ends.
* `bphase_long`: a B phase over x pairs takes at least `6 x^2` steps.  `no_halt_of_leaps`: the time that `N` leaps give.

The long evaluation is in `LeapLong.lean`.
-/

namespace H26350

open TM

/-- How many C steps are certainly possible from `(x, 2n+1, 0)`, with `a = n + 4`. -/
def safe (a x : Nat) : Nat := (x + a).log2 - a.log2 - 1

theorem safe_ok {a x : Nat} (ha : 4 ≤ a) : a * 2 ^ safe a x ≤ x + a := by
  unfold safe
  have h1 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (x + a).log2 ≤ x + a := Nat.log2_self_le (by omega)
  by_cases hs : (x + a).log2 ≤ a.log2 + 1
  · rw [show (x + a).log2 - a.log2 - 1 = 0 by omega, Nat.pow_zero, Nat.mul_one]; omega
  · have h3 : a * 2 ^ ((x + a).log2 - a.log2 - 1) ≤ 2 ^ (a.log2 + 1) * 2 ^ ((x + a).log2 - a.log2 - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← Nat.pow_add, show a.log2 + 1 + ((x + a).log2 - a.log2 - 1) = (x + a).log2 by omega] at h3
    omega

/-- The map with a B phase, or the C steps at the start of a round, done at once. -/
def leap : Nat × Nat × Bool → Option (Nat × Nat × Bool)
  | (x, m, s) =>
    if m % 2 = 0 ∧ 1 ≤ x then some (0, m + 4 * x, if x % 2 = 0 then s else !s)
    else if m % 2 = 1 ∧ m ≤ 3 ∧ s = false ∧ 64 ≤ x then
      let a := m / 2 + 4
      let j := safe a x
      let b := a <<< j
      some (x + j + a - b, 2 * (b - 4) + 1, false)
    else mstep x m s

/-- **A leap is one or more steps of the map**, halting included. -/
theorem leap_spec (p : Nat × Nat × Bool) : ∃ d, 1 ≤ d ∧ iter d p = leap p := by
  obtain ⟨x, m, s⟩ := p
  unfold leap
  simp only
  by_cases hb : m % 2 = 0 ∧ 1 ≤ x
  · rw [ite_eq_left hb]
    obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    exact ⟨x, hb.2, bphase x n s⟩
  · rw [ite_eq_right hb]
    by_cases hc : m % 2 = 1 ∧ m ≤ 3 ∧ s = false ∧ 64 ≤ x
    · rw [ite_eq_left hc]
      obtain ⟨hm, h3, rfl, hx⟩ := hc
      have hs := safe_ok (a := m / 2 + 4) (x := x) (by omega)
      have h := chain_steps_n (safe (m / 2 + 4) x) x (m / 2) (by omega)
      rw [show 2 * (m / 2) + 1 = m by omega] at h
      refine ⟨safe (m / 2 + 4) x, ?_, ?_⟩
      · have h1 : 6 ≤ (x + (m / 2 + 4)).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
        have h2 : (m / 2 + 4).log2 < 3 := (Nat.log2_lt (by omega)).mpr (by omega)
        unfold safe; omega
      · rw [h, Nat.shiftLeft_eq]
    · rw [ite_eq_right hc]
      refine ⟨1, Nat.le_refl 1, ?_⟩
      simp only [iter]
      cases mstep x m s <;> rfl

/-- `N` leaps. -/
def leaps : Nat → Nat × Nat × Bool → Option (Nat × Nat × Bool)
  | 0, p => some p
  | N + 1, p =>
    match leap p with
    | some q => leaps N q
    | none => none

theorem leaps_orbit : ∀ N t p, orbit t = some p → ∃ b, t + N ≤ b ∧ orbit b = leaps N p := by
  intro N
  induction N with
  | zero => intro t p h; exact ⟨t, Nat.le_refl t, h⟩
  | succ N ih =>
    intro t p h
    obtain ⟨d, hd, hl⟩ := leap_spec p
    have h1 := orbit_add d t p h
    simp only [leaps]
    cases e : leap p with
    | none => exact ⟨t + d + N, by omega, orbit_none_add _ (by rw [h1, hl, e]) N⟩
    | some q =>
      obtain ⟨b, hb, h2⟩ := ih (t + d) q (by rw [h1, hl, e])
      exact ⟨b, by omega, h2⟩

/-- **The machine halts from blank tape iff the orbit of `(7, 1, 0)` under the leaps ends.** -/
theorem halts_iff_leap : HaltsFromBlank ↔ ∃ N, leaps N (7, 1, false) = none := by
  rw [halts_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨b, hb, h⟩ := leaps_orbit t 0 (7, 1, false) rfl
    refine ⟨t, ?_⟩
    rw [← h, show b = t + (b - t) by omega]
    exact orbit_none_add t ht _
  · rintro ⟨N, hN⟩
    obtain ⟨b, _, h⟩ := leaps_orbit N 0 (7, 1, false) rfl
    exact ⟨b, by rw [h, hN]⟩

/-! ## The time -/

/-- One step of rule B, with a floor for its length. -/
theorem ruleB_long (n x : Nat) (s : Bool) :
    ∃ k, 6 * n + 10 ≤ k ∧ steps k (Keven (x + 1) n s) = some (Keven x (n + 2) (!s)) := by
  have e : ∀ (Z : Tape), rep (n + 2) [true, true] Z =
      cons true (cons true (rep n [true, true] (cons true (cons true Z)))) := fun Z => by
    rw [show n + 2 = (n + 1) + 1 by omega, rep_succ, ← rep_app_comm]; rfl
  cases s
  · refine ⟨6 * n + 12, by omega, ?_⟩
    unfold Keven
    rw [e]
    exact ruleB0 n x
  · refine ⟨6 * n + 10, Nat.le_refl _, ?_⟩
    unfold Keven
    rw [e, show cons (!true) blank = blank from cons_false_blank]
    exact ruleB1 n x

/-- A B phase over `x` pairs takes at least `6 x^2` steps. -/
theorem bphase_long (x : Nat) : ∀ n s, ∃ k, 6 * (n * x) + 6 * (x * x) ≤ k + 2 * x ∧
    ∃ c, steps k (Keven x n s) = some c := by
  induction x with
  | zero => intro n s; exact ⟨0, by simp, _, rfl⟩
  | succ x ih =>
    intro n s
    obtain ⟨k₁, hk₁, h₁⟩ := ruleB_long n x s
    obtain ⟨k₂, hk₂, c, h₂⟩ := ih (n + 2) (!s)
    refine ⟨k₁ + k₂, ?_, c, steps_seq trans h₁ h₂⟩
    have e1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have e2 : n * (x + 1) = n * x + n := Nat.mul_succ n x
    have e3 : (n + 2) * x = n * x + 2 * x := Nat.add_mul n 2 x
    omega

/-- `N` leaps from blank tape end at the start of a B phase that takes at least `T` steps. -/
def passes (N T : Nat) : Bool :=
  match leaps N (7, 1, false) with
  | some (x, m, _) => m % 2 == 0 && decide (T + 2 * x ≤ 6 * (x * x))
  | none => false

theorem no_halt_of_leaps {N T : Nat} (h : passes N T = true) :
    (∃ p, leaps N (7, 1, false) = some p) ∧ ∃ c, steps T init = some c := by
  unfold passes at h
  split at h
  · next x m s hx =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hm, hT⟩ := h
    refine ⟨⟨_, hx⟩, ?_⟩
    obtain ⟨b, _, hb⟩ := leaps_orbit N 0 (7, 1, false) rfl
    rw [hx] at hb
    obtain ⟨k₁, _, h₁⟩ := orbit_reach b _ _ _ hb
    obtain ⟨k₂, hk₂, c, h₂⟩ := bphase_long x (m / 2) s
    rw [← Kc_even, show 2 * (m / 2) = m by omega] at h₂
    have h := steps_seq trans h₁ h₂
    obtain ⟨r, hr⟩ : ∃ r, k₁ + k₂ = T + r := ⟨k₁ + k₂ - T, by omega⟩
    rw [hr] at h
    exact TM.steps_le trans h
  · cases h

/-- The first 1,000 leaps do not halt (kernel). -/
theorem leaps_1000 : ∃ p, leaps 1000 (7, 1, false) = some p := by
  have h : (leaps 1000 (7, 1, false)).isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.mp h

end H26350

import Reset

/-!
# The reset map in closed form, its orbit, and the time of a reset

`Reset.lean` computes an odd reset by a loop with one turn for every doubling round.  Here the loop is summed up.  For
`t` odd, `t ≥ 7`, let `e = (t + 11) / 2`, let `s` be the least number with `e + s + 2 ≤ 2^(s+3)`, and `P = e + s`,
`B = 2^(s+2)`.  Then (`F_odd`)

* `P = B`: the machine halts;
* `P + 2 = 2 B`: a restart, which ends in the block `6 B + s - 5 + 2 (s mod 2)`;
* otherwise the next block has `P + 2 B - 7 + 2 (P mod 2)` ones.

So one reset is a few operations on `t` (`G`), and `t` never gets smaller (`G_grows`).

* `halts_iff_G`: the machine halts from blank tape iff the orbit of 44 under `G` ends.
* `w_even_long`, `even_long`: the reset of an even block `1^t` takes at least `12 ⌊(t - 4)/4⌋^2` steps.
* `no_halt_of_run`: the time that passing `n` resets gives.
-/

namespace H165234

open TM

/-! ## The loop, summed up -/

/-- What the rounds do, with `P = d + a + 3 + s` and `B = 2^s (a + 3)` at the last round `s`. -/
def last (P B : Nat) : Res :=
  if P = B then .halt else if P + 2 = 2 * B then .rs (2 * B - 3) else .z (P + 2 * B - 7 + 2 * (P % 2))

theorem chain_last (s : Nat) : ∀ f a d : Nat, d < f → d + a + 3 + s + 2 ≤ 2 ^ (s + 1) * (a + 3) →
    (∀ i, i < s → 2 ^ (i + 1) * (a + 3) ≤ d + a + 3 + i + 1) →
    chainF f a d = last (d + a + 3 + s) (2 ^ s * (a + 3)) := by
  induction s with
  | zero =>
    intro f a d hf h _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at h ⊢
    unfold chainF last
    by_cases h0 : d = 0
    · rw [ite_eq_left h0, ite_eq_left (by omega : d + a + 3 = a + 3)]
    rw [ite_eq_right h0, ite_eq_right (by omega : ¬ d + a + 3 = a + 3)]
    by_cases h1 : d < a
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ d + a + 3 + 2 = 2 * (a + 3))]
      unfold sweepv
      split <;> congr 1 <;> omega
    rw [ite_eq_right h1]
    by_cases h2 : d = a
    · rw [ite_eq_left h2, ite_eq_right (by omega : ¬ d + a + 3 + 2 = 2 * (a + 3))]
      congr 1; omega
    rw [ite_eq_right h2, ite_eq_left (by omega : d = a + 1), ite_eq_left (by omega : d + a + 3 + 2 = 2 * (a + 3))]
    congr 1
  | succ s ih =>
    intro f a d hf h hi
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have h0 := hi 0 (by omega)
    simp only [Nat.zero_add, Nat.pow_one, Nat.add_zero] at h0
    unfold chainF
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have e := ih f (2 * a + 3) (d - a - 2) (by omega) ?_ ?_
    · rw [e, show d - a - 2 + (2 * a + 3) + 3 + s = d + a + 3 + (s + 1) by omega, pow_key]
    · rw [← pow_key]; omega
    · intro i his
      have := hi (i + 1) (by omega)
      rw [pow_key] at this
      omega

/-- The number of the last round. -/
def stop (e : Nat) : Nat :=
  let s := e.log2 - 2
  if e + s + 2 ≤ 2 ^ (s + 3) then s else s + 1

theorem two_pow_gt (n : Nat) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem stop_spec {e : Nat} (he : 4 ≤ e) : e + stop e + 2 ≤ 2 ^ (stop e + 3) ∧
    ∀ i, i < stop e → 2 ^ (i + 3) ≤ e + i + 1 := by
  have hlog : 2 ≤ e.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have h1 : 2 ^ e.log2 ≤ e := Nat.log2_self_le (by omega)
  have h2 : e < 2 ^ (e.log2 + 1) := Nat.lt_log2_self
  have low : ∀ i, i < e.log2 - 2 → 2 ^ (i + 3) ≤ e + i + 1 := fun i hi => by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show i + 3 ≤ e.log2 by omega)
    omega
  unfold stop
  simp only
  split
  · next h => exact ⟨h, low⟩
  · next h =>
    constructor
    · rw [show e.log2 + 1 = e.log2 - 2 + 3 by omega] at h2
      have := two_pow_gt (e.log2 - 2)
      have e1 : 2 ^ (e.log2 - 2 + 1 + 3) = 16 * 2 ^ (e.log2 - 2) := by
        rw [Nat.add_assoc, Nat.pow_add]; omega
      have e2 : 2 ^ (e.log2 - 2 + 3) = 8 * 2 ^ (e.log2 - 2) := by rw [Nat.pow_add]; omega
      omega
    · intro i hi
      by_cases hi' : i < e.log2 - 2
      · exact low i hi'
      · rw [show i = e.log2 - 2 by omega]; omega

/-- The rounds from `a = 1`. -/
theorem chain_one (d : Nat) :
    chainF (d + 1) 1 d = last (d + 4 + stop (d + 4)) (2 ^ (stop (d + 4) + 2)) := by
  obtain ⟨h1, h2⟩ := stop_spec (e := d + 4) (by omega)
  have e : ∀ s, 2 ^ s * (1 + 3) = 2 ^ (s + 2) := fun s => by rw [Nat.pow_add]
  have := chain_last (stop (d + 4)) (d + 1) 1 d (by omega) (by rw [e]; exact h1)
    (fun i hi => by rw [e]; have := h2 i hi; omega)
  rw [this, e]

/-! ## The closed map -/

/-- **A reset in closed form**, for `t ≥ 6`; restarts are followed to the next block. -/
def G (t : Nat) : Option Nat :=
  if t % 2 = 0 then some (3 * (t / 2) + 1 + 2 * (t / 2 % 2))
  else
    let e := (t + 11) / 2
    let s := stop e
    let P := e + s
    let B := 2 ^ (s + 2)
    if P = B then none
    else if P + 2 = 2 * B then some (6 * B + s - 5 + 2 * (s % 2))
    else some (P + 2 * B - 7 + 2 * (P % 2))

theorem F_even {t : Nat} (ht : 6 ≤ t) (he : t % 2 = 0) :
    F (.z t) = some (.z (3 * (t / 2) + 1 + 2 * (t / 2 % 2))) := by
  simp only [F]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left he]
  unfold sweepv
  split <;> congr 2 <;> omega

theorem F_odd {t : Nat} (ht : 6 ≤ t) (ho : t % 2 = 1) :
    F (.z t) = (last ((t + 11) / 2 + stop ((t + 11) / 2)) (2 ^ (stop ((t + 11) / 2) + 2))).node := by
  simp only [F]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), chain_one, show (t + 3) / 2 + 4 = (t + 11) / 2 by omega]

/-- A restart after round `s` runs for `s + 1` rounds and ends in a block. -/
theorem F_restart (s : Nat) :
    F (.rs (2 * 2 ^ (s + 2) - 3)) = some (.z (6 * 2 ^ (s + 2) + s - 5 + 2 * (s % 2))) := by
  have hp := two_pow_gt s
  have e2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [Nat.pow_add]; omega
  have e3 : 2 ^ (s + 1 + 2) = 8 * 2 ^ s := by rw [Nat.add_assoc, Nat.pow_add]; omega
  simp only [F]
  have h := chain_last (s + 1) (2 * 2 ^ (s + 2) - 3 + 1) 1 (2 * 2 ^ (s + 2) - 3) (by omega)
    (by rw [show s + 1 + 1 = s + 2 by omega, e2]; omega)
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show i + 1 ≤ s + 1 by omega)
      rw [Nat.pow_succ 2 s] at this
      omega)
  rw [h]
  have e1 : 2 ^ (s + 1) * (1 + 3) = 8 * 2 ^ s := by rw [Nat.pow_succ]; omega
  rw [e1, e2]
  unfold last
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Res.node, Option.some.injEq, Node.z.injEq]
  omega

/-- The machine does what `G` says. -/
theorem G_sem {t : Nat} (ht : 6 ≤ t) : FSem (Zc t) ((G t).map .z) := by
  have h := F_sem (.z t)
  unfold G
  by_cases he : t % 2 = 0
  · rw [ite_eq_left he]
    rw [F_even ht he] at h
    exact h
  · rw [ite_eq_right he]
    rw [F_odd ht (by omega)] at h
    unfold last at h
    simp only
    split
    · next hP => rw [ite_eq_left hP] at h; exact h
    · next hP =>
      rw [ite_eq_right hP] at h
      split
      · next hR =>
        rw [ite_eq_left hR] at h
        have h' := F_sem (.rs (2 * 2 ^ (stop ((t + 11) / 2) + 2) - 3))
        rw [F_restart] at h'
        exact reach_reaches h h'.reaches
      · next hR => rw [ite_eq_right hR] at h; exact h

/-- The blocks grow: `t < G t`. -/
theorem G_grows {t t' : Nat} (ht : 6 ≤ t) (h : G t = some t') : t < t' := by
  unfold G at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · obtain ⟨h1, _⟩ := stop_spec (e := (t + 11) / 2) (by omega)
    rw [Nat.pow_succ 2 (stop ((t + 11) / 2) + 2)] at h1
    simp only at h
    split at h
    · cases h
    · split at h <;> (simp only [Option.some.injEq] at h; omega)

/-! ## The orbit of 44 -/

/-- `n` resets by `G`; `none` once the machine has halted. -/
def iterG : Nat → Nat → Option Nat
  | 0, t => some t
  | n + 1, t =>
    match G t with
    | some t' => iterG n t'
    | none => none

theorem iterG_reach : ∀ n t t', 6 ≤ t → iterG n t = some t' →
    ∃ k, n ≤ k ∧ steps k (Zc t) = some (Zc t') ∧ t + n ≤ t' := by
  intro n
  induction n with
  | zero =>
    intro t t' _ h
    simp only [iterG, Option.some.injEq] at h
    subst h
    exact ⟨0, Nat.le_refl 0, rfl, by omega⟩
  | succ n ih =>
    intro t t' ht h
    simp only [iterG] at h
    cases hG : G t with
    | none => rw [hG] at h; cases h
    | some t₁ =>
      rw [hG] at h
      have hg := G_grows ht hG
      have hs := G_sem ht
      rw [hG] at hs
      obtain ⟨a, ha⟩ := hs
      obtain ⟨k, hk, hr, hl⟩ := ih t₁ t' (by omega) h
      exact ⟨a + 1 + k, by omega, steps_seq trans ha hr, by omega⟩

theorem iterG_halts : ∀ n t, 6 ≤ t → iterG n t = none → Halts trans (Zc t) := by
  intro n
  induction n with
  | zero => intro t _ h; cases h
  | succ n ih =>
    intro t ht h
    simp only [iterG] at h
    have hs := G_sem ht
    cases hG : G t with
    | none => rw [hG] at hs; exact hs
    | some t₁ =>
      rw [hG] at h hs
      have hg := G_grows ht hG
      exact halts_pre hs.reaches (ih t₁ (by omega) h)

theorem blank_44 : Reaches init (Zc 44) := by
  have h0 := F_sem (.z 0)
  have h1 := F_sem (.z 19)
  rw [F_0] at h0
  rw [F_19] at h1
  exact h0.reaches.trans h1.reaches

/-- **The machine halts from blank tape iff the orbit of 44 under the closed map `G` ends.** -/
theorem halts_iff_G : HaltsFromBlank ↔ ∃ n, iterG n 44 = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hne => ?_
    refine not_halts_of_forall trans ?_ hh
    refine forall_of_unbounded trans (fun m => ∃ c, steps m init = some c) (fun N => ?_) (fun _ h => h)
    cases h : iterG N 44 with
    | none => exact absurd ⟨N, h⟩ hne
    | some t =>
      obtain ⟨a, ha⟩ := blank_44
      obtain ⟨k, hk, hr, _⟩ := iterG_reach N 44 t (by omega) h
      exact ⟨a + k, by omega, _, steps_seq trans ha hr⟩
  · rintro ⟨n, hn⟩
    exact halts_pre blank_44 (iterG_halts n 44 (by omega) hn)

/-- `G` ends exactly at the blocks `t = 2^(s+3) - 2 s - 11`. -/
theorem G_none_iff {t : Nat} (ht : 6 ≤ t) : G t = none ↔ ∃ s, t + 2 * s + 11 = 2 ^ (s + 3) := by
  rw [← F_z_none]
  by_cases he : t % 2 = 0
  · rw [F_even ht he]; unfold G; rw [ite_eq_left he]; simp
  · rw [F_odd ht (by omega)]
    unfold G last
    rw [ite_eq_right he]
    simp only
    split
    · simp [Res.node]
    · split <;> simp [Res.node]

/-! ## The time -/

theorem w_even_long (b : Nat) : ∀ y : Nat, ∃ n, 12 * (b * b) ≤ n ∧ ∃ c, steps n (Wc (2 * b) (2 * y + 1)) = some c := by
  have key : ∀ y : Nat, ∃ n, 12 * (b * b) + 8 * (y * b) ≤ n ∧
      steps n (Wc (2 * b) (2 * y + 1)) = some (Zc (2 * y + 1 + 6 * b)) := by
    induction b with
    | zero => intro y; exact ⟨0, by simp, rfl⟩
    | succ b ih =>
      intro y
      have h1 := w_sweep (2 * b) y
      obtain ⟨n, hn, h2⟩ := ih (y + 3)
      rw [show 2 * b + 2 = 2 * (b + 1) by omega] at h1
      rw [show 2 * (y + 3) + 1 = 2 * y + 7 by omega, show 2 * y + 7 + 6 * b = 2 * y + 1 + 6 * (b + 1) by omega] at h2
      refine ⟨8 * y + 18 + n, ?_, steps_seq trans h1 h2⟩
      have e1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have e2 : y * (b + 1) = y * b + y := Nat.mul_succ y b
      have e3 : (y + 3) * b = y * b + 3 * b := Nat.add_mul y 3 b
      omega
  intro y
  obtain ⟨n, hn, h⟩ := key y
  exact ⟨n, by omega, _, h⟩

theorem w_long (x y : Nat) :
    ∃ n, 12 * ((x / 2) * (x / 2)) ≤ n ∧ ∃ c, steps n (Wc x (2 * y + 1)) = some c := by
  by_cases hx : x % 2 = 0
  · have := w_even_long (x / 2) y
    rwa [show 2 * (x / 2) = x by omega] at this
  · have key : ∀ b y : Nat, ∃ n, 12 * (b * b) + 8 * (y * b) ≤ n ∧
        ∃ c, steps n (Wc (2 * b + 1) (2 * y + 1)) = some c := by
      intro b
      induction b with
      | zero => intro y; exact ⟨0, by simp, _, rfl⟩
      | succ b ih =>
        intro y
        have h1 := w_sweep (2 * b + 1) y
        obtain ⟨n, hn, c, h2⟩ := ih (y + 3)
        rw [show 2 * b + 1 + 2 = 2 * (b + 1) + 1 by omega] at h1
        rw [show 2 * (y + 3) + 1 = 2 * y + 7 by omega] at h2
        refine ⟨8 * y + 18 + n, ?_, c, steps_seq trans h1 h2⟩
        have e1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
        have e2 : y * (b + 1) = y * b + y := Nat.mul_succ y b
        have e3 : (y + 3) * b = y * b + 3 * b := Nat.add_mul y 3 b
        omega
    obtain ⟨n, hn, h⟩ := key (x / 2) y
    rw [show 2 * (x / 2) + 1 = x by omega] at h
    exact ⟨n, by omega, h⟩

/-- **The reset of an even block takes at least `12 ⌊(t - 4)/4⌋^2` steps.** -/
theorem even_long {t : Nat} (ht : 6 ≤ t) (he : t % 2 = 0) :
    ∃ n, 12 * (((t - 4) / 4) * ((t - 4) / 4)) ≤ n ∧ ∃ c, steps n (Zc t) = some c := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 6 := ⟨t / 2 - 3, by omega⟩
  obtain ⟨n, hn, c, h⟩ := w_long (k + 1) 3
  rw [show (k + 1) / 2 = (2 * k + 6 - 4) / 4 by omega] at hn
  exact ⟨4 * k + 36 + n, by omega, c, steps_seq trans (z_even k) h⟩

/-- `n` resets from 44 end in an even block, whose reset takes at least `N` steps. -/
def passes (n N : Nat) : Bool :=
  match iterG n 44 with
  | some t => t % 2 == 0 && (let q := (t - 4) / 4; decide (N ≤ 12 * (q * q)))
  | none => false

theorem no_halt_of_run {n N : Nat} (h : passes n N = true) :
    (∃ t, iterG n 44 = some t) ∧ ∃ c, steps N init = some c := by
  unfold passes at h
  split at h
  · next t ht =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨he, hN⟩ := h
    refine ⟨⟨t, ht⟩, ?_⟩
    obtain ⟨a, ha⟩ := blank_44
    obtain ⟨k, _, hr, hl⟩ := iterG_reach n 44 t (by omega) ht
    obtain ⟨m, hm, c, hc⟩ := even_long (t := t) (by omega) he
    have h := steps_seq trans (steps_seq trans ha hr) hc
    obtain ⟨r, hr'⟩ : ∃ r, a + k + m = N + r := ⟨a + k + m - N, by omega⟩
    rw [hr'] at h
    exact TM.steps_le trans h
  · cases h

/-- The first 1,000 resets do not halt (kernel). -/
theorem orbit_1000 : ∃ t, iterG 1000 44 = some t := by
  have h : (iterG 1000 44).isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.mp h

end H165234

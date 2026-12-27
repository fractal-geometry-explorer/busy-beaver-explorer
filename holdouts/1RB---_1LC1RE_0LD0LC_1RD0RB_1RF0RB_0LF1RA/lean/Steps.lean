import Phase

/-!
# 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA: the orbit as a number of steps

Before an overflow from `PS M Y C` the string counts from `Y` up to `2^M` two at a time, and every count is a step
or more (`count_ge`: the string changes, so the configuration does).  So the run from blank tape is defined for
`2^(M-1) - 1 - Y/2` steps once the orbit reaches `(M, Y, C)` (`runs_of_orbit`), with no hypothesis about halting.

* `no_halt_kernel`: the 2000th configuration of the orbit has `M = 170,625`, so no halt in the first `2^170000` steps;
* `Long.lean`: 10,000 overflows with compiled code, `M = 1,037,350`, so no halt in the first `2^1037000` steps.
-/

namespace H132322

open TM

/-- The number written by a list of bits, lowest first. -/
def val : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * val l

theorem val_bitsOf : ∀ (w v : Nat), val (bitsOf w v) = v % 2 ^ w
  | 0, v => by simp [bitsOf, val, Nat.mod_one]
  | w + 1, v => by
    rw [bitsOf_succ, val, val_bitsOf w (v / 2), Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
    have : (v % 2 == 1) = true ↔ v % 2 = 1 := by simp
    by_cases h : v % 2 = 1
    · rw [ite_eq_left (this.2 h), h]
    · rw [ite_eq_right (fun e => h (this.1 e))]; omega

theorem enc_inj : ∀ (l l' : List Bool) (T : Tape), l.length = l'.length → enc l T = enc l' T → l = l'
  | [], [], _, _, _ => rfl
  | b :: l, b' :: l', T, hl, h => by
    have h1 := congrFun h 1
    have h2 : enc l T = enc l' T := funext fun i => congrFun h (i + 2)
    simp only [enc, cons_succ, cons_zero] at h1
    rw [h1, enc_inj l l' T (by simpa using hl) h2]

/-- **`n` counts take `n` steps or more.** -/
theorem count_ge (w v l c : Nat) (L T : Tape) : ∀ n : Nat, v + 2 * n < 2 ^ (w + 1) → c + n < 2 ^ l →
    ∃ t, n ≤ t ∧ steps t ⟨enc (false :: bitsOf (w + 1) v) L, ctr (bitsOf l c) T, .E⟩ =
      some ⟨enc (false :: bitsOf (w + 1) (v + 2 * n)) L, ctr (bitsOf l (c + n)) T, .E⟩
  | 0, _, _ => ⟨0, Nat.le_refl _, rfl⟩
  | n + 1, hv, hc => by
    obtain ⟨t, ht, hs⟩ := count_ge w v l c L T n (by omega) (by omega)
    have h := count_nat w (v + 2 * n) (by omega) (bitsOf l (c + n)) (false_mem_bitsOf l (c + n) (by omega)) L T
    rw [bitsOf_inc l (c + n) (by omega)] at h
    obtain ⟨u, hu⟩ := h
    have hu0 : u ≠ 0 := by
      rintro rfl
      have e := congrArg Cfg.l (Option.some.inj hu)
      have e2 := enc_inj _ _ L (by simp [length_bitsOf]) e
      have e3 := congrArg val (List.cons.inj e2).2
      rw [val_bitsOf, val_bitsOf, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
      omega
    refine ⟨t + u, by omega, ?_⟩
    rw [show v + 2 * (n + 1) = v + 2 * n + 2 by omega, show c + (n + 1) = c + n + 1 by omega]
    exact TM.steps_seq trans hs hu

/-- Once the orbit reaches `(M, Y, C)`, the run is defined for `2^(M-1) - 1 - Y/2` steps. -/
theorem runs_of_orbit {N M Y C : Nat} (h : orbit N = some (M, Y, C)) :
    ∀ s, s ≤ 2 ^ (M - 1) - 1 - Y / 2 → ∃ c, steps s init = some c := by
  obtain ⟨⟨h3, hY, -⟩, t, -, hs⟩ := orbit_reach N _ h
  simp only at h3 hY hs
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp := pow_succ' m
  generalize hH : C + 2 ^ m - Y / 2 = H
  have hb : H + 1 < 2 ^ (H + 1) := Nat.lt_two_pow_self
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ m - 1 - Y / 2 := ⟨_, rfl⟩
  obtain ⟨u, hu, hc⟩ := count_ge m Y (H + 1) C L0 (cN 0) n (by omega) (by omega)
  rw [← PS_bits _ _ _ _ (by omega)] at hc
  intro s hsn
  obtain ⟨d, e⟩ : ∃ d, t + u = s + d := ⟨t + u - s, by omega⟩
  have := TM.steps_seq trans hs hc
  rw [e] at this
  exact TM.steps_le trans this

set_option exponentiation.threshold 200000 in
theorem orbit_2000 : (orbit 2000).map (fun p => decide (2 ^ 170000 + 1 + p.2.1 / 2 ≤ 2 ^ (p.1 - 1))) = some true := by
  decide +kernel

/-- **No halt in the first `2^170000` steps**, kernel only. -/
theorem no_halt_kernel : ∀ s, s ≤ 2 ^ 170000 → ∃ c, steps s init = some c := by
  have h := orbit_2000
  cases e : orbit 2000 with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨M, Y, C⟩ := p
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    intro s hs
    exact runs_of_orbit e s (by omega)

end H132322

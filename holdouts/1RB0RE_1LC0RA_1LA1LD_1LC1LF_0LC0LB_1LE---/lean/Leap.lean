import Adic

/-!
# Leaps over 2^d phases, and halting-time bounds

`orbG_shift` (`Adic.lean`): `3^n * z` more ones at a phase start give `8^n * z` more after n phases, with the same tails.
So `leap` makes `2^d` phases by splitting the counter as `y + 3^n * z`, with n half of the phases, and working on `y`.
`leap_spec`: that is `2^d` steps of the orbit of `phiG`.  The numbers grow by 8/3 per phase, and the time needed grows
about in step with their number of digits.

`halt_after`: if `leap` ends with more than `3 * 10^B` ones, a halt comes after more than `10^(2B)` steps, since the
rounds of the next phase alone take that long (`rounds_time`).  `time103424`, `time17454`, `time58362` and `time104936`
say this for the four holdouts with this table.  It bounds the halting time and decides nothing.
-/

namespace H103424

open TM

/-! ## Leaps -/

/-- A phase start: the counter, and the tail. -/
abbrev Ph := Nat × List Nat

/-- `n` phases of `phiG` without a halt lead from `s` to `s'`. -/
def Leads (n : Nat) (s s' : Ph) : Prop := 5 ≤ s.1 → orbG s n = .ps s'.1 s'.2

/-- `f` on a counter with the multiple `t * z` taken off, which comes back as `u * z`.  At least 100 ones are left. -/
def split (t u : Nat) (f : Ph → Option Ph) (s : Ph) : Option Ph :=
  if s.1 < t + 100 then f s
  else
    let z := (s.1 - 100) / t
    match f (s.1 - t * z, s.2) with
    | some (y, T) => some (y + u * z, T)
    | none => none

/-- One phase. -/
def one (s : Ph) : Option Ph :=
  match phiG s with
  | .ps M T => some (M, T)
  | _ => none

/-- `2^d` phases, with the powers `(3^(2^(d-1)), 8^(2^(d-1)))`, ..., `(3, 8)` given. -/
def leap : List (Nat × Nat) → Ph → Option Ph
  | [], s => one s
  | (t, u) :: ps, s =>
    match split t u (leap ps) s with
    | some s₁ => split t u (leap ps) s₁
    | none => none

def powers : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 =>
    match powers d with
    | [] => [(3, 8)]
    | (t, u) :: ps => (t * t, u * u) :: (t, u) :: ps

theorem powers_succ (d : Nat) : powers (d + 1) = (3 ^ 2 ^ d, 8 ^ 2 ^ d) :: powers d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : powers (d + 1 + 1) = match powers (d + 1) with
      | [] => [(3, 8)]
      | (t, u) :: ps => (t * t, u * u) :: (t, u) :: ps := rfl
    rw [h, ih]
    simp only [← Nat.pow_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]

theorem split_spec (n : Nat) (f : Ph → Option Ph) (hf : ∀ s s', f s = some s' → Leads n s s') (s s' : Ph)
    (h : split (3 ^ n) (8 ^ n) f s = some s') : Leads n s s' := by
  unfold split at h
  split at h
  · exact hf _ _ h
  · rename_i hlt
    obtain ⟨M, T⟩ := s
    simp only at h hlt
    split at h
    · rename_i y T' hy
      cases h
      intro _
      have hle : 3 ^ n * ((M - 100) / 3 ^ n) ≤ M - 100 := Nat.mul_div_le _ _
      have hs := orbG_shift n (M - 3 ^ n * ((M - 100) / 3 ^ n)) ((M - 100) / 3 ^ n) T (by omega)
      rw [Nat.sub_add_cancel (by omega), hf _ _ hy (by show 5 ≤ M - _; omega)] at hs
      exact hs
    · cases h

theorem leads_ge {n : Nat} {s s' : Ph} (h : Leads n s s') (h5 : 5 ≤ s.1) : 5 ≤ s'.1 := by
  have hg := orbG_good s.1 s.2 h5 n
  rw [show ((s.1, s.2) : Nat × List Nat) = s from rfl, h h5] at hg
  exact hg

theorem leap_spec : ∀ (d : Nat) (s s' : Ph), leap (powers d) s = some s' → Leads (2 ^ d) s s' := by
  intro d
  induction d with
  | zero =>
    intro s s' h _
    have h : one s = some s' := h
    unfold one at h
    split at h
    · rename_i M T e
      cases h
      exact e
    · cases h
  | succ d ih =>
    intro s s' h h5
    rw [powers_succ] at h
    simp only [leap] at h
    split at h
    · rename_i s₁ h1
      have a := split_spec _ _ ih _ _ h1
      have b := split_spec _ _ ih _ _ h
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [Nat.pow_succ]; omega, orbG_add, a h5]
      exact b (leads_ge a h5)
    · cases h

/-! ## Time -/

/-- `j` rounds take at least `12 j^2` steps. -/
theorem rounds_time (j k m : Nat) (R : Tape) : ∃ s, 12 * (j * j) ≤ s ∧
    steps s ⟨blank, cons false (cons true (rep k [true, false] (rep (3 * j + m) [true] R))), .D⟩ =
      some ⟨blank, cons false (cons true (rep (k + 4 * j) [true, false] (rep m [true] R))), .D⟩ := by
  induction j generalizing m with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    rw [show 3 * 0 + m = m by omega, show k + 4 * 0 = k by omega]
    rfl
  | succ j ih =>
    obtain ⟨s, hs, h1⟩ := ih (m + 3)
    have h2 := round (k + 4 * j) m R
    rw [wall_four] at h2
    rw [show 3 * (j + 1) + m = 3 * j + (m + 3) by omega, show k + 4 * (j + 1) = k + 4 * j + 4 by omega]
    refine ⟨_, ?_, steps_seq trans h1 h2⟩
    have e : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega

/-- The evaluated check: `2^d` phases from PS(M, T) succeed, and end with at least `3 * 10^B + 5` ones. -/
def far (d M : Nat) (T : List Nat) (B : Nat) : Bool :=
  match leap (powers d) (M, T) with
  | some (y, _) => decide (3 * 10 ^ B + 5 ≤ y)
  | none => false

/-- **Halting time by leaps.** -/
theorem halt_after {c₀ : Config} {t₀ M d B : Nat} {T : List Nat} (h₀ : steps t₀ c₀ = some (PS M (enc T)))
    (h5 : 5 ≤ M) (h : far d M T B = true) {N : Nat} {ch : Config} (hN : steps N c₀ = some ch) (hh : step ch = none) :
    10 ^ (2 * B) < N := by
  unfold far at h
  split at h
  · rename_i y T' hl
    have hy := of_decide_eq_true h
    obtain ⟨t₁, -, h₁⟩ := (orbG_spec h₀ (2 ^ d)).1 y T' (leap_spec d _ _ hl h5)
    have h₂ := start (3 * ((y - 5) / 3) + (y - 5) % 3) (enc T')
    obtain ⟨t₃, ht₃, h₃⟩ := rounds_time ((y - 5) / 3) 5 ((y - 5) % 3) (enc T')
    rw [show 3 * ((y - 5) / 3) + (y - 5) % 3 + 5 = y by omega] at h₂
    have hc := steps_seq trans h₁ (steps_seq trans h₂ h₃)
    have hB : 10 ^ B ≤ (y - 5) / 3 := by omega
    have hsq : 10 ^ (2 * B) ≤ (y - 5) / 3 * ((y - 5) / 3) := by
      rw [show 2 * B = B + B by omega, Nat.pow_add]
      exact Nat.mul_le_mul hB hB
    have hpos : 0 < 10 ^ (2 * B) := Nat.pow_pos (by decide)
    generalize hK : t₁ + (52 + t₃) = K at hc
    rcases Nat.lt_or_ge N K with hlt | hge
    · have e := steps_halt H103424.trans hN hh (K - N - 1)
      rw [show N + (K - N - 1 + 1) = K by omega, hc] at e
      cases e
    · omega
  · cases h

/-! ## The four machines -/

theorem steps_mirror {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (f : St → Q)
    (hf : ∀ c, TM.step δ (mirrorCfg f c) = (step c).map (mirrorCfg f)) (n : Nat) (c : Config) :
    TM.steps δ n (mirrorCfg f c) = (steps n c).map (mirrorCfg f) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, hf c]
    cases h : step c with
    | none => rw [show TM.step H103424.trans c = none from h]; rfl
    | some c' => rw [show TM.step H103424.trans c = some c' from h]; exact ih c'

/-- `halt_after` for a mirrored machine `δ`, from blank tape in its state `f q`. -/
theorem halt_mirror {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (f : St → Q)
    (hf : ∀ c, TM.step δ (mirrorCfg f c) = (step c).map (mirrorCfg f)) {q : St} {t₀ M d B : Nat} {T : List Nat}
    (h₀ : steps t₀ (blankCfg q) = some (PS M (enc T))) (h5 : 5 ≤ M) (h : far d M T B = true) {N : Nat} {ch : Cfg Q}
    (hN : TM.steps δ N (blankCfg (f q)) = some ch) (hh : TM.step δ ch = none) : 10 ^ (2 * B) < N := by
  rw [← mirrorCfg_blank, steps_mirror δ f hf] at hN
  cases hs : steps N (blankCfg q) with
  | none => rw [hs] at hN; cases hN
  | some e =>
    rw [hs] at hN
    cases hN
    rw [hf e] at hh
    cases he : step e with
    | none => exact halt_after h₀ h5 h hs he
    | some e' => rw [he] at hh; cases hh

/-- 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---, from PS(9, []). -/
theorem time103424 {d B : Nat} (h : far d 9 [] B = true) {N : Nat} {ch : Config}
    (hN : steps N init = some ch) (hh : step ch = none) : 10 ^ (2 * B) < N :=
  halt_after blank9 (by decide) h hN hh

/-- 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA, from PS(11, [6]). -/
theorem time17454 {d B : Nat} (h : far d 11 [6] B = true) {N : Nat} {ch : Cfg H17454.St}
    (hN : TM.steps H17454.trans N (blankCfg .A) = some ch) (hh : TM.step H17454.trans ch = none) : 10 ^ (2 * B) < N :=
  halt_mirror H17454.trans to17454 (step_mirrorCfg trans H17454.trans to17454 iso17454) blankF (by decide) h hN hh

/-- 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---, from PS(15, []). -/
theorem time58362 {d B : Nat} (h : far d 15 [] B = true) {N : Nat} {ch : Cfg H58362.St}
    (hN : TM.steps H58362.trans N (blankCfg .A) = some ch) (hh : TM.step H58362.trans ch = none) : 10 ^ (2 * B) < N :=
  halt_mirror H58362.trans to58362 (step_mirrorCfg trans H58362.trans to58362 iso58362) blankC (by decide) h hN hh

/-- 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---, from PS(5, []). -/
theorem time104936 {d B : Nat} (h : far d 5 [] B = true) {N : Nat} {ch : Cfg H104936.St}
    (hN : TM.steps H104936.trans N (blankCfg .A) = some ch) (hh : TM.step H104936.trans ch = none) :
    10 ^ (2 * B) < N :=
  halt_mirror H104936.trans to104936 (step_mirrorCfg trans H104936.trans to104936 iso104936) blankB (by decide) h hN hh

end H103424

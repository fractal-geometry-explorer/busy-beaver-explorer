import EpochG

/-!
# Every epoch up to width 64,543,873,000, just before the filling (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

`EpochG.lean` stops at width 63,629,140,425 only because its digit bound `nb` uses 2^25 ≤ 3^16, a crude
bound for log_3 2.  Here the bound is `Z0 - 12` digits (the clean-up needs 12 zero digits above the number) for every width up to
`W2 = 64,543,872,999`, proved from the intermediate fraction (semiconvergent) 8,875,904 / 14,067,975 of log_3 2 (from above):
`2^14067975 ≤ 3^8875904` and `2^3699 ≤ 3^2334` are checked by the kernel (numbers of 14 million
bits), and 64,543,872,999 = 4588 · 14,067,975 + 3,699 gives `2^W2 ≤ 3^(Z0 - 12)` exactly (with no digit to
spare).  `gstep2` is `gstep` with that bound.

**`no_halt_filling`**: the machine reaches the E→A flip of every width up to 64,543,873,000 without halting.
At the next widths the number E-mode writes leaves fewer than 12 zero digits in the block, and from width
64,543,873,016 its clean-up reaches the end of the tape (see `collision/README.md`, "The filling").
Kernel only.
-/

namespace H154101

open TM

/-- `2^q ≤ 3^p` and `2^r ≤ 3^s` give `2^(q·k + r) ≤ 3^(p·k + s)`. -/
theorem pow_split (q p k r s : Nat) (h1 : 2 ^ q ≤ 3 ^ p) (h2 : 2 ^ r ≤ 3 ^ s) :
    2 ^ (q * k + r) ≤ 3 ^ (p * k + s) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 k) h2

set_option maxRecDepth 100000 in
theorem conv_ok : 2 ^ 14067975 ≤ 3 ^ 8875904 := Nat.le_of_ble_eq_true (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rest_ok : 2 ^ 3699 ≤ 3 ^ 2334 := Nat.le_of_ble_eq_true (by decide +kernel)

def W2 : Nat := 64543872999

theorem W2_split : 14067975 * 4588 + 3699 = W2 := by unfold W2; omega
theorem Z0_split : 8875904 * 4588 + 2334 = Z0 - 12 := by unfold Z0; omega

/-- (No `omega` after this fact is in context: it would try to evaluate the power.) -/
theorem two_pow_W2 : 2 ^ W2 ≤ 3 ^ (Z0 - 12) := by
  have h := pow_split 14067975 8875904 4588 3699 2334 conv_ok rest_ok
  rw [W2_split, Z0_split] at h; exact h

theorem aEf_le2 (w : Nat) (hw : 318 ≤ w) : aEf w + 40 < 2 ^ w := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := tab_shape ((w - 13) % 54) (Nat.mod_lt _ (by decide))
  unfold aEf cF; rw [h1, h2]
  have : (3 * 2 ^ w - (tEA.getD ((w - 13) % 54) (0, 0, 0, 0)).2.2.2) / 243 ≤ 3 * 2 ^ w / 243 :=
    Nat.div_le_div_right (by omega)
  have : 2 ^ 318 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have : 1000 ≤ 2 ^ 318 := by decide
  omega

theorem aEf_fits (w : Nat) (hw : 318 ≤ w) (hW : w ≤ W2) : aEf w + 40 < 3 ^ (Z0 - 12) :=
  Nat.lt_of_lt_of_le (aEf_le2 w hw) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hW) two_pow_W2)

/-- A flip with the 3-word counter at the end, the number at most `Z0 - 12` digits long. -/
def Gd2 (s : FS) : Prop :=
  s.k = 3 ∧ s.i < 9 ∧ 5 ≤ s.m ∧ s.n + s.K = Z0 ∧ 2 ≤ s.n ∧ s.v + 40 < 3 ^ s.n ∧ s.n ≤ Z0 - 12 ∧ 318 ≤ s.w

theorem gstep2 (s : FS) (hG : Gd2 s) (hW : s.w ≤ W2) : ∃ s', blockStep s = some s' ∧ Gd2 s' := by
  obtain ⟨hk, hi, hm, hZ, hn, hv, hnb, hw⟩ := hG
  have hA := aAf_le s.w
  have hu : s.v + aAf s.w < 3 ^ s.n := by omega
  obtain ⟨used, k1, i1, m1, hc, rfl, hi1, hm1, hU⟩ :=
    clean_some s.n s.K s.i s.m (s.v + aAf s.w) hi hm (by omega)
  have hE : 3 * Z0 + 200 ≤ eAf s.w := by
    have h1 := eAf_ge s.w
    have h2 : 2 ^ 318 ≤ 2 ^ s.w := Nat.pow_le_pow_right (by decide) hw
    have h3 : (3 * 2 ^ 318 - 300) / 81 * 16 ≤ (3 * 2 ^ s.w - 300) / 81 * 16 :=
      Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
    have := big318; omega
  have hU' : used + 9 ≤ eAf s.w + eEf s.w := by unfold Z0 at hE hZ; omega
  have hx := aEf_fits s.w hw hW
  have hn1 : ndig (aEf s.w + 40) (aEf s.w + 40) 2 ≤ Z0 - 12 :=
    ndig_le _ _ hx _ _ (by unfold Z0; omega)
  have hn2 : 2 ≤ ndig (aEf s.w + 40) (aEf s.w + 40) 2 := ndig_ge _ _ _
  have hn3 : aEf s.w + 40 < 3 ^ ndig (aEf s.w + 40) (aEf s.w + 40) 2 := ndig_spec _ _ _ (lt_three_pow _)
  unfold blockStep
  simp only
  rw [if_pos ⟨by omega, hn, hu, gok_term s.n s.n _ s.K hn hu (by omega) (by unfold Z0 at hZ hnb; omega),
    Or.inr ⟨Or.inl hk, by rw [hk]; exact hi⟩⟩, hk, hc]
  simp only
  rw [if_pos (by omega)]
  have hvis : (visE (s.n + s.K) 3 i1 m1 (eAf s.w + eEf s.w - used)).1 = s.n + s.K := by simp [visE]
  rw [if_pos ⟨hn2, by omega, by rw [hvis]; unfold Z0 at hZ hn1; omega⟩]
  refine ⟨_, rfl, ?_⟩
  refine ⟨by simp [visE], ?_, ?_, ?_, hn2, hn3, by simp only; omega, by simp only; omega⟩
  · simp only [visE, show (3 : Nat) ≠ 0 by decide, ↓reduceIte, Lk]; exact Nat.mod_lt _ (by decide)
  · simp only [visE, show (3 : Nat) ≠ 0 by decide, ↓reduceIte, Lk]
    have : 1 ≤ (eAf s.w + eEf s.w - used) / 9 := by omega
    omega
  · simp only; rw [hvis]; unfold Z0 at hZ hn1 ⊢; omega

theorem G2_318 : Gd2 s318 := by unfold Gd2 s318 Z0; decide

theorem reach_all2 : ∀ j, 318 + j ≤ W2 + 1 → ∃ s : FS, s.w = 318 + j ∧ Gd2 s ∧ Reaches init (Flip s)
  | 0, _ => ⟨s318, rfl, G2_318, reach318⟩
  | j + 1, h => by
    obtain ⟨s, hw, hG, hR⟩ := reach_all2 j (by omega)
    obtain ⟨s', hs, hG'⟩ := gstep2 s hG (by omega)
    obtain ⟨-, hw', -⟩ := blockStep_sends s s' hs
    exact ⟨s', by omega, hG', hR.trans (blockStep_sound s s' hs)⟩

/-- **No halt before width 64,543,873,000.**  For every width `W` from 318 to 64,543,873,000 the machine,
started on a blank tape, reaches the E→A flip of width `W`; it has not halted on the way. -/
theorem no_halt_filling (W : Nat) (h1 : 318 ≤ W) (h2 : W ≤ 64543873000) :
    ∃ s : FS, s.w = W ∧ Reaches init (Flip s) := by
  obtain ⟨s, hw, -, hR⟩ := reach_all2 (W - 318) (by unfold W2; omega)
  exact ⟨s, by omega, hR⟩

/-! ## The halt on one branch of the filling

A visit (E-send) that crosses the zero digits and meets `1101` followed by a 0 cell halts four steps later (in F
on a 0).  On one branch of the filling (`collision/README.md`) the end becomes `0001 0110 1101` after the clean-up
of width 64,543,873,018, then `1101 0110 1101` during the clean-up of width 64,543,873,020, and the next visit
halts. -/

theorem front_halt_eval (L R : Tape) :
    steps 4 ⟨L, app [true, true, false, true, false] R, .E⟩ = some ⟨app [true, true, false, false] L, app [false] R, .F⟩ :=
  rfl

theorem front_halt (a : Nat) (L R : Tape) :
    TM.Halts trans ⟨L, rep a zw (app [true, true, false, true, false] R), .E⟩ :=
  ⟨a * 4 + 4, _, steps_seq trans (ezeros a L _) (front_halt_eval _ R), rfl⟩

end H154101

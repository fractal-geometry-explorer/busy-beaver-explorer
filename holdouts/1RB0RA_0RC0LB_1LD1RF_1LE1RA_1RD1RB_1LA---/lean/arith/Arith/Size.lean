import Mathlib
import Arith.Reading

/-! # Sizes as real numbers

`th a = log_φ (a √5) - 3`, so that a block of size `v l` has `th ≈ l`.  Blocks are compared with levels by comparing `th a`
with the natural number `l`, with a margin `ep E = 2^(-E)` that swallows every added constant up to 10 once `l ≥ 2 E + 40`. -/

namespace H97509
open Real

noncomputable def th (a : ℕ) : ℝ := logb goldenRatio (a * √5) - 3
noncomputable def ep (E : ℕ) : ℝ := 1 / 2^E
/-- `log_φ` -/
noncomputable def L (x : ℝ) : ℝ := logb goldenRatio x

theorem v_fib (l : ℕ) : v l + 2 = Nat.fib (l+3) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | l+2 =>
      have h1 := ih l (by omega); have h2 := ih (l+1) (by omega)
      rw [show l+2+3 = (l+3)+2 by omega, Nat.fib_add_two, v_two, ← h1, show l+3+1 = l+1+3 by omega, ← h2]; omega

theorem v_real (l : ℕ) : |((v l : ℝ) + 2) * √5 - goldenRatio^(l+3)| ≤ 1 := by
  have h : ((v l : ℝ) + 2) = Nat.fib (l+3) := by rw [← v_fib]; push_cast; ring
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [h, Real.coe_fib_eq, div_mul_cancel₀ _ h5, sub_sub_cancel_left, abs_neg, abs_pow]
  have : |goldenConj| ≤ 1 := by
    rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]
  exact pow_le_one₀ (abs_nonneg _) this

theorem phi_ge : (3/2:ℝ) ≤ goldenRatio := by
  have : (2:ℝ) ≤ √5 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold goldenRatio; linarith

theorem phi_big {E l : ℕ} (h : 2*E + 40 ≤ l) : (2:ℝ)^(E+20) ≤ goldenRatio^(l+3) := by
  have h1 : (goldenRatio:ℝ)^2 = goldenRatio + 1 := goldenRatio_sq
  calc (2:ℝ)^(E+20) ≤ (goldenRatio^2)^(E+20) := by
        rw [h1]; gcongr; linarith [phi_ge]
    _ = goldenRatio^(2*(E+20)) := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)

theorem ep_pos (E : ℕ) : 0 < ep E := by unfold ep; positivity
theorem ep_le {E : ℕ} (hE : 3 ≤ E) : ep E ≤ 1/8 := by
  unfold ep
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc (1:ℝ) * 8 = 2^3 := by norm_num
    _ ≤ 2^E := pow_le_pow_right₀ (by norm_num) hE
    _ = 1 * 2^E := by ring
theorem ep_big (E : ℕ) : (37:ℝ) ≤ 2^(E+20) * (ep E / 4) := by
  unfold ep; rw [pow_add]; field_simp; norm_num

theorem th_lt {a : ℕ} {y : ℝ} (ha : 0 < a) : th a ≤ y ↔ (a:ℝ) * √5 ≤ goldenRatio ^ (y+3) := by
  unfold th
  rw [sub_le_iff_le_add, Real.logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)]

theorem th_gt {a : ℕ} {y : ℝ} (ha : 0 < a) : y ≤ th a ↔ goldenRatio ^ (y+3) ≤ (a:ℝ) * √5 := by
  unfold th
  rw [le_sub_iff_add_le, Real.le_logb_iff_rpow_le one_lt_goldenRatio (by positivity)]

theorem phi_ep {E : ℕ} (hE : 3 ≤ E) : goldenRatio ^ (-(ep E)) ≤ 1 - (ep E) / 4 := by
  have hl : (1/3:ℝ) ≤ log goldenRatio := by
    have h2 := phi_ge
    have := Real.one_sub_inv_le_log_of_pos (x := goldenRatio) goldenRatio_pos
    have h3 : goldenRatio⁻¹ ≤ (3/2:ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    have h4 : ((3/2:ℝ))⁻¹ = 2/3 := by norm_num
    linarith
  rw [Real.rpow_def_of_pos goldenRatio_pos]
  set x := log goldenRatio * (ep E) with hx
  have e0 := ep_pos E
  have e1 := ep_le hE
  have x0 : (ep E)/3 ≤ x := by rw [hx]; nlinarith
  rw [show log goldenRatio * -(ep E) = -x by rw [hx]; ring]
  calc exp (-x) ≤ exp (-((ep E)/3)) := by gcongr
    _ = (exp ((ep E)/3))⁻¹ := by rw [Real.exp_neg]
    _ ≤ (1 + (ep E)/3)⁻¹ := by
        have := Real.add_one_le_exp ((ep E)/3)
        gcongr; linarith
    _ ≤ 1 - (ep E)/4 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

theorem sqrt5_le : √5 ≤ (3:ℝ) := by
  rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3^2 by norm_num]; simp]; exact Real.sqrt_le_sqrt (by norm_num)

theorem phi_ep' {E : ℕ} (hE : 3 ≤ E) : 1 + (ep E)/4 ≤ goldenRatio^(ep E) := by
  have := phi_ep hE
  rw [Real.rpow_neg goldenRatio_pos.le] at this
  have p : 0 < goldenRatio^(ep E) := Real.rpow_pos_of_pos goldenRatio_pos _
  rw [inv_le_iff_one_le_mul₀ p] at this
  have e0 := ep_pos E
  have e1 := ep_le hE
  nlinarith

/-- a block whose `th` is below `l` is below `v l`, with room for 10 -/
theorem lt_v {E a l : ℕ} (hE : 3 ≤ E) (hl : 2*E + 40 ≤ l) (ha : 0 < a) (h : th a ≤ l - (ep E)) : a + 10 ≤ v l := by
  rw [th_lt ha, show (l:ℝ) - (ep E) + 3 = ((l+3 : ℕ):ℝ) + -(ep E) by push_cast; ring, Real.rpow_add goldenRatio_pos, Real.rpow_natCast] at h
  have h1 := phi_ep hE; have h2 := phi_big hl; have h3 := (abs_le.mp (v_real l)).1
  have h5 := sqrt5_le
  have : ((a:ℝ) + 12) * √5 ≤ (v l + 2) * √5 := by
    have : goldenRatio^(l+3) * goldenRatio^(-(ep E)) ≤ goldenRatio^(l+3) * (1 - (ep E)/4) := by gcongr
    rw [mul_sub, mul_one] at this
    have k : (37:ℝ) ≤ goldenRatio^(l+3) * ((ep E)/4) := by 
      calc (37:ℝ) ≤ _ := ep_big E
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by have := ep_pos E; positivity)
    have r1 : ((a:ℝ) + 12) * √5 = a * √5 + 12 * √5 := by ring
    linarith
  have := le_of_mul_le_mul_right this (by positivity)
  have : ((a + 12 : ℕ) : ℝ) ≤ ((v l + 2 : ℕ):ℝ) := by push_cast; linarith
  have := Nat.cast_le.mp this
  omega

theorem gt_v {E a l : ℕ} (hE : 3 ≤ E) (hl : 2*E + 40 ≤ l) (ha : 0 < a) (h : l + (ep E) ≤ th a) : v l + 10 ≤ a := by
  rw [th_gt ha, show (l:ℝ) + (ep E) + 3 = ((l+3 : ℕ):ℝ) + (ep E) by push_cast; ring, Real.rpow_add goldenRatio_pos, Real.rpow_natCast] at h
  have h1 := phi_ep' hE
  have h2 := phi_big hl; have h3 := (abs_le.mp (v_real l)).2
  have h5 := sqrt5_le
  have : ((v l : ℝ) + 10) * √5 ≤ a * √5 := by
    have : goldenRatio^(l+3) * (1 + (ep E)/4) ≤ goldenRatio^(l+3) * goldenRatio^(ep E) := by gcongr
    rw [mul_add, mul_one] at this
    have k : (37:ℝ) ≤ goldenRatio^(l+3) * ((ep E)/4) := by 
      calc (37:ℝ) ≤ _ := ep_big E
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by have := ep_pos E; positivity)
    have r1 : ((v l:ℝ) + 10) * √5 = (v l + 2) * √5 + 8 * √5 := by ring
    linarith
  have := le_of_mul_le_mul_right this (by positivity)
  have : ((v l + 10 : ℕ) : ℝ) ≤ ((a : ℕ):ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp this

/-- the same against `2 v l` -/
theorem lt_two_v {E a l : ℕ} (hE : 3 ≤ E) (hl : 2*E + 40 ≤ l) (ha : 0 < a) (h : th a ≤ l + L 2 - (ep E)) : a + 10 ≤ 2 * v l := by
  rw [th_lt ha, show (l:ℝ) + L 2 - (ep E) + 3 = ((l+3 : ℕ):ℝ) + -(ep E) + L 2 by push_cast; ring, Real.rpow_add goldenRatio_pos,
    Real.rpow_add goldenRatio_pos, Real.rpow_natCast, L, Real.rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' two_pos] at h
  have h2 := phi_big hl; have h3 := (abs_le.mp (v_real l)).1
  have h5 := sqrt5_le
  have : ((a:ℝ) + 14) * √5 ≤ (2 * (v l + 2)) * √5 := by
    have : goldenRatio^(l+3) * goldenRatio^(-(ep E)) ≤ goldenRatio^(l+3) * (1 - (ep E)/4) := by gcongr; exact phi_ep hE
    rw [mul_sub, mul_one] at this
    have k : (37:ℝ) ≤ goldenRatio^(l+3) * ((ep E)/4) := by 
      calc (37:ℝ) ≤ _ := ep_big E
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by have := ep_pos E; positivity)
    have r1 : ((a:ℝ) + 14) * √5 = a * √5 + 14 * √5 := by ring
    have r2 : (2 * ((v l:ℝ) + 2)) * √5 = 2 * ((v l + 2) * √5) := by ring
    linarith
  have := le_of_mul_le_mul_right this (by positivity)
  have : ((a + 14 : ℕ) : ℝ) ≤ ((2 * (v l + 2) : ℕ):ℝ) := by push_cast; linarith
  have := Nat.cast_le.mp this
  omega

theorem gt_two_v {E a l : ℕ} (hE : 3 ≤ E) (hl : 2*E + 40 ≤ l) (ha : 0 < a) (h : l + L 2 + (ep E) ≤ th a) : 2 * v l + 10 ≤ a := by
  rw [th_gt ha, show (l:ℝ) + L 2 + (ep E) + 3 = ((l+3 : ℕ):ℝ) + (ep E) + L 2 by push_cast; ring, Real.rpow_add goldenRatio_pos,
    Real.rpow_add goldenRatio_pos, Real.rpow_natCast, L, Real.rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' two_pos] at h
  have h2 := phi_big hl; have h3 := (abs_le.mp (v_real l)).2
  have h5 := sqrt5_le
  have : (2 * (v l : ℝ) + 10) * √5 ≤ a * √5 := by
    have : goldenRatio^(l+3) * (1 + (ep E)/4) ≤ goldenRatio^(l+3) * goldenRatio^(ep E) := by gcongr; exact phi_ep' hE
    rw [mul_add, mul_one] at this
    have k : (37:ℝ) ≤ goldenRatio^(l+3) * ((ep E)/4) := by 
      calc (37:ℝ) ≤ _ := ep_big E
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by have := ep_pos E; positivity)
    have r1 : (2 * (v l:ℝ) + 10) * √5 = 2 * ((v l + 2) * √5) + 6 * √5 := by ring
    linarith
  have := le_of_mul_le_mul_right this (by positivity)
  have : ((2 * v l + 10 : ℕ) : ℝ) ≤ ((a : ℕ):ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp this

theorem th_mul {c a : ℕ} (hc : 0 < c) (ha : 0 < a) : th (c*a) = th a + L c := by
  unfold th L
  push_cast
  rw [show (c:ℝ) * a * √5 = c * (a * √5) by ring, Real.logb_mul (by positivity) (by positivity)]; ring

theorem th_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : th a ≤ th b := by
  unfold th
  have : logb goldenRatio (a * √5) ≤ logb goldenRatio (b * √5) :=
    Real.logb_le_logb_of_le one_lt_goldenRatio (by positivity) (by gcongr)
  linarith

end H97509

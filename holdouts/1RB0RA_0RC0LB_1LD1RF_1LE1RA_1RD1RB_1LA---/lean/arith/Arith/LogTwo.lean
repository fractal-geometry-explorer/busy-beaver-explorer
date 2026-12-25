import Arith.Atanh

/-! # `log_φ 2`, computed

`log 2 = 18 atanh (1/26) - 2 atanh (1/4801) + 8 atanh (1/8749)` and
`log φ = 23 atanh (3√5/1550) + 6 atanh (25√5/3499) + 13 atanh (259√5/26347)`. -/

namespace H97509
open Real

theorem log_ser {x z : ℝ} (h0 : 0 < x) (h1 : x < 1) (hz : x^2 = z) : log (1+x) - log (1-x) = 2/x * Ser z := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_pos h0]; exact h1)).tsum_eq
  rw [← h, Ser, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← hz, ← pow_mul, show 2*(k+1) = 2*k+1+1 by ring, pow_succ _ (2*k+1)]
  field_simp

theorem log_ser' {a b z : ℝ} (hb : 0 < b) (hab : b < a) (hz : b^2 / a^2 = z) : log (a+b) - log (a-b) = 2*a/b * Ser z := by
  have ha : 0 < a := hb.trans hab
  have h := log_ser (x := b/a) (z := z) (by positivity) ((div_lt_one ha).mpr hab) (by rw [div_pow]; exact hz)
  rw [show 1 + b/a = (a+b)/a by field_simp, show 1 - b/a = (a-b)/a by field_simp, Real.log_div (by linarith) ha.ne',
    Real.log_div (by linarith) ha.ne'] at h
  rw [show 2*a/b = 2/(b/a) by field_simp, ← h]; ring

theorem log2_eq : log 2 = 468 * Ser ((1:ℕ)/(676:ℕ)) + 69992 * Ser ((1:ℕ)/(76545001:ℕ)) - 9602 * Ser ((1:ℕ)/(23049601:ℕ)) := by
  have h1 := log_ser' (a := 26) (b := 1) (z := (1:ℕ)/(676:ℕ)) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_ser' (a := 4801) (b := 1) (z := (1:ℕ)/(23049601:ℕ)) (by norm_num) (by norm_num) (by norm_num)
  have h3 := log_ser' (a := 8749) (b := 1) (z := (1:ℕ)/(76545001:ℕ)) (by norm_num) (by norm_num) (by norm_num)
  have l : ∀ a b c d : ℕ, log ((2^a * 3^b * 5^c * 7^d : ℕ):ℝ) = a * log 2 + b * log 3 + c * log 5 + d * log 7 := by
    intro a b c d
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
  have e1 := l 0 3 0 0
  have e2 := l 0 0 2 0
  have e3 := l 1 0 0 4
  have e4 := l 6 1 2 0
  have e5 := l 1 0 4 1
  have e6 := l 2 7 0 0
  norm_num at h1 h2 h3 e1 e2 e3 e4 e5 e6 ⊢
  linarith

theorem log4 {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (i j k : ℕ) :
    log (x * y^i * z^j * w^k) = log x + i * log y + j * log z + k * log w := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

theorem logphi_eq : 19425 * (√5 * log goldenRatio) =
    230833750 * Ser ((45:ℕ)/(2402500:ℕ)) + 16312338 * Ser ((3125:ℕ)/(12243001:ℕ)) + 25688325 * Ser ((335405:ℕ)/(694164409:ℕ)) := by
  have s0 : 0 < √5 := by positivity
  have s1 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have s2 : √5 < 3 := by nlinarith
  have s3 : 2 < √5 := by nlinarith
  have h1 := log_ser' (a := 1550) (b := 3*√5) (z := (45:ℕ)/(2402500:ℕ)) (by positivity) (by linarith) (by rw [mul_pow, pow_two √5, s1]; norm_num)
  have h2 := log_ser' (a := 3499) (b := 25*√5) (z := (3125:ℕ)/(12243001:ℕ)) (by positivity) (by linarith) (by rw [mul_pow, pow_two √5, s1]; norm_num)
  have h3 := log_ser' (a := 26347) (b := 259*√5) (z := (335405:ℕ)/(694164409:ℕ)) (by positivity) (by linarith) (by rw [mul_pow, pow_two √5, s1]; norm_num)
  -- the factors: `φ`, `√5`, `4 ± √5` and `9 ± √5`
  have p := goldenRatio_pos
  have g : goldenRatio = (1 + √5)/2 := rfl
  have key : 23 * (log (1550 + 3*√5) - log (1550 - 3*√5)) + 6 * (log (3499 + 25*√5) - log (3499 - 25*√5)) +
      13 * (log (26347 + 259*√5) - log (26347 - 259*√5)) = 2 * log goldenRatio := by
    have q0 : ∀ n, √5^(n+2) = 5 * √5^n := fun n => by rw [pow_add, pow_two, s1]; ring
    have q2 : √5^2 = 5 := by rw [pow_two, s1]
    have q3 := q0 1
    have q4 := q0 2
    have q5 := q0 3
    have q6 := q0 4
    have q7 := q0 5
    have q8 := q0 6
    have q9 := q0 7
    have q10 := q0 8
    have q11 := q0 9
    have q12 := q0 10
    have q13 := q0 11
    have q14 := q0 12
    simp only [Nat.reduceAdd, pow_one] at q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    have e1 : (1550 + 3*√5) * (4 + √5)^3 * (9 + √5)^2 * 2^5 = (1550 - 3*√5) * (4 - √5)^3 * (9 - √5)^2 * (3 + √5)^5 := by
      ring_nf; simp only [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]; ring
    have e2 : (3499 + 25*√5) * (4 - √5)^5 * (9 + √5)^1 * (3 + √5)^6 = (3499 - 25*√5) * (4 + √5)^5 * (9 - √5)^1 * 2^6 := by
      ring_nf; simp only [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]; ring
    have e3 : (26347 + 259*√5) * (4 - √5)^3 * (9 - √5)^4 * (3 + √5)^6 = (26347 - 259*√5) * (4 + √5)^3 * (9 + √5)^4 * 2^6 := by
      ring_nf; simp only [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]; ring
    have e4 : 2 * goldenRatio^2 = 3 + √5 := by rw [g]; ring_nf; rw [q2]; ring
    have p1 : 0 < 1550 - 3*√5 := by linarith
    have p2 : 0 < 3499 - 25*√5 := by linarith
    have p3 : 0 < 26347 - 259*√5 := by linarith
    have p4 : 0 < 4 - √5 := by linarith
    have p5 : 0 < 9 - √5 := by linarith
    have e1 := congrArg log e1
    have e2 := congrArg log e2
    have e3 := congrArg log e3
    have e4 := congrArg log e4
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e4
    rw [log4 (by positivity) (by positivity) (by positivity) (by positivity), log4 p1 p4 p5 (by positivity)] at e1
    rw [log4 (by positivity) p4 (by positivity) (by positivity), log4 p2 (by positivity) p5 (by positivity)] at e2
    rw [log4 (by positivity) p4 p5 (by positivity), log4 p3 (by positivity) (by positivity) (by positivity)] at e3
    push_cast at e1 e2 e3 e4
    linarith
  rw [h1, h2, h3] at key
  field_simp at key ⊢
  linarith

/-! ### The computation -/

/-- enough terms for `w` bits -/
def serA (w p q : ℕ) : Option (ℕ × ℕ) := ser w p q 8 (w / (Nat.log2 (q^16 / p^16) * 16) + 1)

/-- about `√5 2^w`: a quotient of a Lucas and a Fibonacci number -/
def sqrt5F (w : ℕ) : ℕ :=
  let u := Nat.fastFibAux (w * 73 / 100 + 10)
  ((2 * u.2 - u.1) <<< w) / u.1

/-- `log_φ 2` to `q` bits, computed with `w` bits -/
def l2Of (w q : ℕ) : Option ℕ :=
  match serA w 1 676, serA w 1 23049601, serA w 1 76545001, serA w 45 2402500, serA w 3125 12243001, serA w 335405 694164409 with
  | some (s1, d1), some (s2, d2), some (s3, d3), some (s4, d4), some (s5, d5), some (s6, d6) =>
    let U := 468 * s1 + 69992 * s3 - 9602 * (s2 + d2)
    let dU := 468 * d1 + 69992 * d3 + 9602 * d2
    let W := 230833750 * s4 + 16312338 * s5 + 25688325 * s6
    let dW := 230833750 * d4 + 16312338 * d5 + 25688325 * d6
    let r := sqrt5F w - 2
    let X := r * U
    let l := ((19425 * X) / (W + dW)) >>> (w - q)
    if q ≤ w ∧ 9602 * (s2 + d2) ≤ 468 * s1 + 69992 * s3 ∧ 1 ≤ W ∧ r * r ≤ 5 <<< (2*w) ∧ 5 <<< (2*w) ≤ (r + 4) * (r + 4) ∧
        19425 * (X + r * dU + 4 * (U + dU)) ≤ ((l + 1) * W) <<< (w - q) then some l
    else none
  | _, _, _, _, _, _ => none

theorem l2Of_ok {w q l : ℕ} (h : l2Of w q = some l) : (l:ℝ) ≤ logb goldenRatio 2 * 2^q ∧ logb goldenRatio 2 * 2^q ≤ l + 1 := by
  unfold l2Of at h
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h
  split at h
  swap
  · cases h
  rename_i s1 d1 s2 d2 s3 d3 s4 d4 s5 d5 s6 d6 h1 h2 h3 h4 h5 h6
  obtain ⟨a1, b1⟩ := ser_ok h1
  obtain ⟨a2, b2⟩ := ser_ok h2
  obtain ⟨a3, b3⟩ := ser_ok h3
  obtain ⟨a4, b4⟩ := ser_ok h4
  obtain ⟨a5, b5⟩ := ser_ok h5
  obtain ⟨a6, b6⟩ := ser_ok h6
  clear h1 h2 h3 h4 h5 h6
  have e1 := log2_eq
  have e2 := logphi_eq
  generalize Ser _ = S1 at a1 b1 e1
  generalize Ser _ = S2 at a2 b2 e1
  generalize Ser _ = S3 at a3 b3 e1
  generalize Ser _ = S4 at a4 b4 e2
  generalize Ser _ = S5 at a5 b5 e2
  generalize Ser _ = S6 at a6 b6 e2
  have hU : ∀ U, 9602 * (s2 + d2) ≤ 468 * s1 + 69992 * s3 → U = 468 * s1 + 69992 * s3 - 9602 * (s2 + d2) →
      (U:ℝ) ≤ log 2 * 2^w ∧ log 2 * 2^w ≤ U + ((468 * d1 + 69992 * d3 + 9602 * d2 : ℕ):ℝ) := by
    intro U c hU
    have : ((U + 9602 * (s2 + d2) : ℕ):ℝ) = ((468 * s1 + 69992 * s3 : ℕ):ℝ) := by exact_mod_cast (by omega)
    push_cast at this ⊢
    rw [e1]
    constructor <;> linarith
  have hW : ((230833750 * s4 + 16312338 * s5 + 25688325 * s6 : ℕ):ℝ) ≤ 19425 * (√5 * log goldenRatio) * 2^w ∧
      19425 * (√5 * log goldenRatio) * 2^w ≤ ((230833750 * s4 + 16312338 * s5 + 25688325 * s6 : ℕ):ℝ) + ((230833750 * d4 + 16312338 * d5 + 25688325 * d6 : ℕ):ℝ) := by
    push_cast
    rw [e2]
    constructor <;> linarith
  clear a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 e1 e2
  split at h
  swap
  · cases h
  rename_i hh
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hh
  have hU := hU _ c2 rfl
  simp only [Option.some.injEq] at h
  rw [h] at c6
  generalize 468 * s1 + 69992 * s3 - 9602 * (s2 + d2) = U at *
  generalize 468 * d1 + 69992 * d3 + 9602 * d2 = dU at *
  generalize 230833750 * s4 + 16312338 * s5 + 25688325 * s6 = W at *
  generalize 230833750 * d4 + 16312338 * d5 + 25688325 * d6 = dW at *
  generalize sqrt5F w - 2 = r at *
  obtain ⟨j, rfl⟩ : ∃ j, w = q + j := ⟨w - q, by omega⟩
  rw [Nat.add_sub_cancel_left] at h c6
  -- the square root
  have w0 : (0:ℝ) < 2^(q+j) := by positivity
  have s5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have r1 : (r:ℝ) ≤ √5 * 2^(q+j) := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).mpr ?_
    have c4 : ((r*r : ℕ):ℝ) ≤ ((5 * 2^(2*(q+j)) : ℕ):ℝ) := by exact_mod_cast c4
    push_cast at c4
    calc (r:ℝ)*r ≤ 5 * 2^(2*(q+j)) := c4
      _ = (√5 * √5) * (2^(q+j) * 2^(q+j)) := by rw [s5, ← pow_add, two_mul]
      _ = _ := by ring
  have r2 : √5 * 2^(q+j) ≤ r + 4 := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).mpr ?_
    have c5 : ((5 * 2^(2*(q+j)) : ℕ):ℝ) ≤ (((r+4)*(r+4) : ℕ):ℝ) := by exact_mod_cast c5
    push_cast at c5
    calc √5 * 2^(q+j) * (√5 * 2^(q+j)) = (√5 * √5) * (2^(q+j) * 2^(q+j)) := by ring
      _ = 5 * 2^(2*(q+j)) := by rw [s5, ← pow_add, two_mul]
      _ ≤ _ := c5
  have lp : 0 < log goldenRatio := Real.log_pos one_lt_goldenRatio
  have k1 : l * 2^j * (W + dW) ≤ 19425 * (r * U) := by
    rw [← h]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
  have k1 : (l:ℝ) * 2^j * (W + dW) ≤ 19425 * (r * U) := by exact_mod_cast k1
  have k2 : (19425:ℝ) * ((r + 4) * (U + dU)) ≤ (l + 1) * W * 2^j := by
    have : ((19425 * (r * U + r * dU + 4 * (U + dU)) : ℕ):ℝ) ≤ (((l + 1) * W * 2^j : ℕ):ℝ) := by exact_mod_cast c6
    push_cast at this; linarith
  obtain ⟨u1, u2⟩ := hU
  obtain ⟨w1, w2⟩ := hW
  have U0 : (0:ℝ) ≤ U := Nat.cast_nonneg _
  have j0 : (0:ℝ) < 2^j := by positivity
  have q0 : (0:ℝ) < 2^q := by positivity
  have W0 : (0:ℝ) < W := by exact_mod_cast c3
  have s0 : 0 < √5 := by positivity
  have L0 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have big : (0:ℝ) < 19425 * √5 * (2^q * 2^j) * (2^q * 2^j) := by positivity
  unfold Real.logb
  rw [div_mul_eq_mul_div, le_div_iff₀ lp, div_le_iff₀ lp]
  rw [pow_add] at *
  constructor
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 19425 * √5 * (2^q * 2^j) * 2^j)
    calc (l:ℝ) * log goldenRatio * (19425 * √5 * (2^q * 2^j) * 2^j) = l * 2^j * (19425 * (√5 * log goldenRatio) * (2^q * 2^j)) := by ring
      _ ≤ l * 2^j * (W + dW) := by gcongr
      _ ≤ 19425 * (r * U) := k1
      _ ≤ 19425 * ((√5 * (2^q * 2^j)) * (log 2 * (2^q * 2^j))) := by gcongr
      _ = _ := by ring
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 19425 * √5 * (2^q * 2^j) * 2^j)
    calc log 2 * 2^q * (19425 * √5 * (2^q * 2^j) * 2^j) = 19425 * ((√5 * (2^q * 2^j)) * (log 2 * (2^q * 2^j))) := by ring
      _ ≤ 19425 * ((r + 4) * (U + dU)) := by gcongr
      _ ≤ (l + 1) * W * 2^j := k2
      _ ≤ (l + 1) * (19425 * (√5 * log goldenRatio) * (2^q * 2^j)) * 2^j := by gcongr
      _ = _ := by ring

#print axioms l2Of_ok

end H97509

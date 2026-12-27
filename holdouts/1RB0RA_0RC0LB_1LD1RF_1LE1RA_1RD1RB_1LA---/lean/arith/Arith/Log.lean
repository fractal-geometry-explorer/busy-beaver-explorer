import Arith.Reader

/-! # The logarithms are right -/

namespace H97509
open Real

theorem L_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := Real.logb_mul hx.ne' hy.ne'
theorem L_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : L (x/y) = L x - L y := Real.logb_div hx.ne' hy.ne'
theorem L_phi : L goldenRatio = 1 := Real.logb_self_eq_one one_lt_goldenRatio
theorem L_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y := Real.logb_le_logb_of_le one_lt_goldenRatio hx h

theorem div_lo {a b : ℕ} : ((a/b : ℕ):ℝ) ≤ a / b := Nat.cast_div_le
theorem div_hi {a b : ℕ} (hb : 0 < b) : (a:ℝ) / b ≤ ((a/b + 1 : ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have := Nat.lt_div_mul_add (a := a) hb
  have h : a ≤ (a/b+1)*b := by rw [Nat.add_mul, one_mul]; exact this.le
  exact_mod_cast h

/-- the normalisation: divide by `φ` if the lower bound allows -/
theorem lg_norm {Q : ℕ} {f : ℕ × ℕ} (f1 : 0 < f.1) (f2 : (f.1:ℝ) ≤ goldenRatio * 2^Q) (f3 : goldenRatio * 2^Q ≤ f.2)
    {lo hi : ℕ} {z : ℝ} (hz : 0 < z) (h1 : (lo:ℝ) ≤ z * 2^Q) (h2 : z * 2^Q ≤ hi) :
    ∃ z', 0 < z' ∧ L z = ((if f.2 ≤ lo then 1 else 0 : ℕ):ℝ) + L z' ∧
      (((if f.2 ≤ lo then lo * 2^Q / f.2 else lo : ℕ)):ℝ) ≤ z' * 2^Q ∧
      z' * 2^Q ≤ ((if f.2 ≤ lo then hi * 2^Q / f.1 + 1 else hi : ℕ):ℝ) := by
  have p := goldenRatio_pos
  have q : (0:ℝ) < 2^Q := by positivity
  split
  · refine ⟨z / goldenRatio, by positivity, by rw [L_div hz p, L_phi]; push_cast; ring, ?_, ?_⟩
    · refine le_trans div_lo ?_
      push_cast
      have g2 : (0:ℝ) < f.2 := lt_of_lt_of_le (by positivity) f3
      rw [div_le_iff₀ g2]
      calc (lo:ℝ) * 2^Q ≤ (z * 2^Q) * 2^Q := by gcongr
        _ = z / goldenRatio * 2^Q * (goldenRatio * 2^Q) := by field_simp
        _ ≤ _ := by gcongr
    · refine le_trans ?_ (div_hi f1)
      push_cast
      have g1 : (0:ℝ) < f.1 := by exact_mod_cast f1
      rw [le_div_iff₀ g1]
      calc z / goldenRatio * 2^Q * f.1 ≤ z / goldenRatio * 2^Q * (goldenRatio * 2^Q) := by gcongr
        _ = (z * 2^Q) * 2^Q := by field_simp
        _ ≤ _ := by gcongr
  · exact ⟨z, hz, by simp, h1, h2⟩

theorem lg_spec (n : ℕ) {Q : ℕ} {f : ℕ × ℕ} (f1 : 2^Q ≤ f.1) (f2 : (f.1:ℝ) ≤ goldenRatio * 2^Q) (f3 : goldenRatio * 2^Q ≤ f.2)
    {lo hi : ℕ} {z : ℝ} (hz : 0 < z) (h1 : (lo:ℝ) ≤ z * 2^Q) (h2 : z * 2^Q ≤ hi) {r : ℤ × ℤ} (h : lg n Q f lo hi = some r) :
    (r.1:ℝ) ≤ L z * 2^n ∧ L z * 2^n ≤ r.2 := by
  induction n generalizing Q f lo hi z r with
  | zero =>
    have q : (0:ℝ) < 2^Q := by positivity
    obtain ⟨z', p', e, a, b⟩ := lg_norm (lt_of_lt_of_le (by positivity) f1) f2 f3 hz h1 h2
    unfold lg at h
    simp only at h
    generalize (if f.2 ≤ lo then lo * 2^Q / f.2 else lo) = l at *
    generalize (if f.2 ≤ lo then hi * 2^Q / f.1 + 1 else hi) = h' at *
    generalize (if f.2 ≤ lo then 1 else 0 : ℕ) = s at *
    split at h
    swap
    · cases h
    rename_i c
    cases h
    obtain ⟨c1, c2⟩ := c
    have c1 : ((2^Q : ℕ):ℝ) ≤ _ := Nat.cast_le.mpr c1
    have c2 : _ ≤ ((2*2^Q : ℕ):ℝ) := Nat.cast_le.mpr c2
    push_cast at c1 c2 a b
    have d1 : 1 ≤ z' := by
      have : 1 * (2:ℝ)^Q ≤ z' * 2^Q := by linarith
      exact le_of_mul_le_mul_right this q
    have d2 : z' ≤ 2 := by
      have : z' * (2:ℝ)^Q ≤ 2 * 2^Q := by linarith
      exact le_of_mul_le_mul_right this q
    have l1 : 0 ≤ L z' := by have := L_mono one_pos d1; rwa [L_one] at this
    have l2 : L z' ≤ 2 := by
      have := L_mono p' (d2.trans (show (2:ℝ) ≤ goldenRatio * goldenRatio by nlinarith [phi_ge]))
      rw [L_mul goldenRatio_pos goldenRatio_pos, L_phi] at this; linarith
    rw [e]; push_cast
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨z', p', e, a, b⟩ := lg_norm (lt_of_lt_of_le (by positivity) f1) f2 f3 hz h1 h2
    unfold lg at h
    simp only at h
    generalize (if f.2 ≤ lo then lo * 2^Q / f.2 else lo) = l at *
    generalize (if f.2 ≤ lo then hi * 2^Q / f.1 + 1 else hi) = h at *
    generalize (if f.2 ≤ lo then 1 else 0 : ℕ) = r at *
    split at h
    · cases h
    rename_i hQ
    obtain ⟨Q, rfl⟩ : ∃ k, Q = k + 2 := ⟨Q - 2, by omega⟩
    simp only [Option.map_eq_some_iff, Nat.add_sub_cancel] at h
    obtain ⟨u, hu, rfl⟩ := h
    have q4 : (2:ℝ)^(Q+2+2) = 4 * 4 * 2^Q := by rw [pow_add, pow_add]; ring
    have q2 : (2:ℝ)^(Q+2) = 4 * 2^Q := by rw [pow_add]; ring
    have q0 : (0:ℝ) < 2^Q := by positivity
    obtain ⟨g1, g2⟩ := ih (z := z'*z') (by simp only; rw [pow_add] at f1; omega)
        (by simp only; refine le_trans div_lo ?_; push_cast; rw [q2] at f2; linarith)
        (by simp only; refine le_trans ?_ (div_hi (by norm_num)); push_cast; rw [q2] at f3; linarith) (by positivity) (by
        refine le_trans div_lo ?_
        push_cast
        rw [div_le_iff₀ (by positivity), q4]
        rw [q2] at a
        calc (l:ℝ) * l ≤ (z' * (4 * 2^Q)) * (z' * (4 * 2^Q)) := by gcongr
          _ = _ := by ring) (by
        refine le_trans ?_ (div_hi (by positivity))
        push_cast
        rw [le_div_iff₀ (by positivity), q4]
        rw [q2] at b
        calc z' * z' * 2^Q * (4 * 4 * 2^Q) = (z' * (4 * 2^Q)) * (z' * (4 * 2^Q)) := by ring
          _ ≤ _ := by gcongr) hu
    rw [L_mul p' p'] at g1 g2
    rw [e]; push_cast
    rw [pow_succ]
    constructor <;> linarith

theorem lgP_spec {P n k : ℕ} (hn : 0 < n) {r : ℤ × ℤ} (h : lgP P n k = some r) :
    (r.1:ℝ) ≤ L (n / 2^k) * 2^P ∧ L (n / 2^k) * 2^P ≤ r.2 := by
  unfold lgP at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i c
  generalize 2*P + 100 = Q at *
  generalize isqrt (5 * 2^(2*Q)) = s at *
  obtain ⟨c1, c2⟩ := c
  have q : (0:ℝ) < 2^Q := by positivity
  have c1 : ((s*s : ℕ):ℝ) ≤ ((5 * 2^(2*Q) : ℕ):ℝ) := Nat.cast_le.mpr c1
  have c2 : ((5 * 2^(2*Q) : ℕ):ℝ) ≤ (((s+1)*(s+1) : ℕ):ℝ) := Nat.cast_le.mpr c2.le
  have e5 : (((5 * 2^(2*Q) : ℕ)):ℝ) = (√5 * 2^Q) * (√5 * 2^Q) := by
    push_cast
    rw [show √5 * 2^Q * (√5 * 2^Q) = (√5 * √5) * (2^Q * 2^Q) by ring, Real.mul_self_sqrt (by norm_num), two_mul, pow_add]
  rw [e5] at c1 c2
  push_cast at c1 c2
  have s1 : (s:ℝ) ≤ √5 * 2^Q := (mul_self_le_mul_self_iff (by positivity) (by positivity)).mpr c1
  have s2 : √5 * 2^Q ≤ s + 1 := (mul_self_le_mul_self_iff (by positivity) (by positivity)).mpr c2
  have eg : goldenRatio * 2^Q = (2^Q + √5 * 2^Q) / 2 := by unfold goldenRatio; ring
  refine lg_spec P (f := ((2^Q + s) / 2, (2^Q + s) / 2 + 1)) ?_ ?_ ?_ (by positivity) ?_ ?_ h
  · have h5 : (2:ℝ) ≤ √5 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : (1:ℝ) ≤ 2^Q := one_le_pow₀ (by norm_num)
    have : ((2^Q : ℕ):ℝ) ≤ s := by push_cast; nlinarith
    have : 2^Q ≤ s := Nat.cast_le.mp this
    simp only; omega
  · refine le_trans div_lo ?_
    push_cast; rw [eg]; linarith
  · have h : 2^Q + s + 1 ≤ 2 * ((2^Q + s) / 2 + 1) := by omega
    have h : ((2^Q + s + 1 : ℕ):ℝ) ≤ ((2 * ((2^Q + s) / 2 + 1) : ℕ):ℝ) := Nat.cast_le.mpr h
    rw [eg]; push_cast at h ⊢; linarith
  · refine le_trans div_lo ?_
    push_cast; exact le_of_eq (by ring)
  · refine le_trans ?_ (div_hi (by positivity))
    push_cast; exact le_of_eq (by ring)

theorem half_lo (a : ℤ) : ((a/2 : ℤ):ℝ) ≤ a/2 := by
  have : 2 * (a/2) ≤ a := by omega
  have : (2:ℝ) * ((a/2 : ℤ):ℝ) ≤ a := by exact_mod_cast this
  linarith
theorem half_hi (a : ℤ) : (a:ℝ)/2 ≤ ((a/2 : ℤ):ℝ) + 1 := by
  have : a ≤ 2 * (a/2 + 1) := by omega
  have : (a:ℝ) ≤ 2 * (((a/2 : ℤ):ℝ) + 1) := by exact_mod_cast this
  linarith

theorem mkCon_ok {P lo hi : ℕ} {C : Con} (h0 : 0 < lo) (hle : lo ≤ hi) (h : mkCon P lo hi = some C) : C.Ok lo hi ∧ C.P = P ∧ C.up = true := by
  unfold mkCon at h
  simp only at h
  generalize Nat.log2 lo = k at h
  split at h
  swap
  · cases h
  rename_i two s u w b0 b1 h2 h3 h7 h5 hb0 hb1
  cases h
  have r2 := lgP_spec (by norm_num) h2
  have r3 := lgP_spec (by norm_num) h3
  have r7 := lgP_spec (by norm_num) h7
  have r5 := lgP_spec (by norm_num) h5
  have r0 := lgP_spec h0 hb0
  have r1 := lgP_spec (by omega) hb1
  have two0 : (0:ℝ) < 2 := two_pos
  have a0 : (0:ℝ) < lo := by exact_mod_cast h0
  have a1 : (0:ℝ) < hi := by exact_mod_cast (by omega : 0 < hi)
  have L4 : L ((2:ℝ)^2) = 2 * L 2 := by rw [L_pow]; norm_num
  rw [L_div (by norm_num) (by positivity)] at r2 r3 r7 r5
  rw [L_div a0 (by positivity), L_pow] at r0
  rw [L_div a1 (by positivity), L_pow] at r1
  rw [L4] at r7 r5
  simp only [pow_zero, pow_one, L_one, sub_zero, Nat.cast_ofNat] at r2 r3 r7 r5
  have h5' : L (√5) = L 5 / 2 := by
    have : L 5 = L √5 + L √5 := by rw [← L_mul (by positivity) (by positivity), Real.mul_self_sqrt (by norm_num)]
    linarith
  have ht : ∀ a : ℕ, (0:ℝ) < a → th a = L a + L 5 / 2 - 3 := by
    intro a ha
    rw [← h5', ← L_mul ha (by positivity)]; rfl
  have hw1 := half_lo (w.1 + 2*two.1)
  have hw2 := half_hi (w.2 + 2*two.2)
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have t1 := mul_le_mul_of_nonneg_left r2.1 k0
  have t2 := mul_le_mul_of_nonneg_left r2.2 k0
  push_cast at hw1 hw2
  refine ⟨⟨h0, hle, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩ <;> unfold Con.D <;> simp only <;> (try rw [ht _ a0, ht _ a1]) <;> push_cast <;>
    constructor <;> linarith

#print axioms mkCon_ok

end H97509

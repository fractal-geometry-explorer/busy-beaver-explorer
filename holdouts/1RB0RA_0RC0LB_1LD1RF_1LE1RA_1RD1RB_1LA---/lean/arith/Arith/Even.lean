import Arith.Jump

/-! # Long stretches of even blocks in one step -/

namespace H97509
open Real

variable {C : Con} {lo hi : ℕ} {m0 x0 : ℕ}

attribute [local irreducible] cells

theorem bdOk_spec (hC : C.Ok lo hi) {g c : ℤ} {t r : ℤ × ℤ} {k : ℕ} (h : bdOk C g t k c r = true) {y : ℝ} (h1 : (t.1:ℝ) ≤ y)
    (h2 : y ≤ t.2) {n : ℕ} (hn : n ≤ k) (u : ℤ) : (g:ℝ) < |y + n * (3 * L 2 * C.D) - c - u * C.D| := by
  obtain ⟨p, q⟩ := r
  unfold bdOk at h
  obtain ⟨hq, h⟩ := of_decide_eq_true h
  simp only at hq h
  generalize hf : q * (t.1 - c) / C.D = f at h
  generalize he : max (q * (3 * C.two.1) - p * C.D).natAbs (q * (3 * C.two.2) - p * C.D).natAbs = e at h
  have D0 := C.D_pos
  by_contra hc
  rw [not_lt] at hc
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (n:ℝ) ≤ k := by exact_mod_cast hn
  have e1 : |((q * (3 * C.two.1) - p * C.D : ℤ):ℝ)| ≤ e := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast he ▸ le_max_left _ _
  have e2 : |((q * (3 * C.two.2) - p * C.D : ℤ):ℝ)| ≤ e := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast he ▸ le_max_right _ _
  have e3 : |q * (3 * L 2 * C.D) - p * C.D| ≤ e := by
    push_cast at e1 e2
    rw [abs_le] at e1 e2 ⊢
    have a1 := mul_le_mul_of_nonneg_left hC.two.1 hq'.le
    have a2 := mul_le_mul_of_nonneg_left hC.two.2 hq'.le
    constructor <;> nlinarith
  have a1 : |q * (y + n * (3 * L 2 * C.D) - c - u * C.D)| ≤ q * g := by rw [abs_mul, abs_of_pos hq']; gcongr
  have a2 : |n * (q * (3 * L 2 * C.D) - p * C.D)| ≤ k * e := by rw [abs_mul, Nat.abs_cast]; gcongr
  have a3 : (q * (y + n * (3 * L 2 * C.D) - c - u * C.D) : ℝ) =
      q * (y - c) + n * (q * (3 * L 2 * C.D) - p * C.D) - ((q * u - n * p : ℤ):ℝ) * C.D := by push_cast; ring
  rw [a3] at a1
  obtain ⟨b1, b2⟩ := abs_le.mp a1
  obtain ⟨c1, c2⟩ := abs_le.mp a2
  rw [lt_min_iff] at h
  obtain ⟨d1, d2⟩ := h
  have d1 : (q:ℝ) * g + k * e < q * (t.1 - c) - f * C.D := by exact_mod_cast d1
  have d2 : (q:ℝ) * g + k * e < f * C.D + C.D - q * (t.2 - c) := by exact_mod_cast d2
  have i1 := mul_le_mul_of_nonneg_left h1 hq'.le
  have i2 := mul_le_mul_of_nonneg_left h2 hq'.le
  have j1 : (f:ℝ) * C.D < ((q * u - n * p : ℤ):ℝ) * C.D := by linarith
  have j2 : ((q * u - n * p : ℤ):ℝ) * C.D < ((f + 1 : ℤ):ℝ) * C.D := by push_cast at *; linarith
  have := Int.cast_lt.mp (lt_of_mul_lt_mul_right j1 D0.le)
  have := Int.cast_lt.mp (lt_of_mul_lt_mul_right j2 D0.le)
  omega

theorem clear_spec (hC : C.Ok lo hi) {cv : List (ℤ × ℤ)} {cs : List Cell} {g : ℤ} {t : ℤ × ℤ} {k : ℕ} (h : clear C cv cs g t k = true)
    {y : ℝ} (h1 : (t.1:ℝ) ≤ y) (h2 : y ≤ t.2) {n : ℕ} (hn : n ≤ k) : ∀ c ∈ cs, ∀ u : ℤ,
      (g:ℝ) < |y + n * (3 * L 2 * C.D) - c.lo - u * C.D| := by
  intro c hc u
  unfold clear at h
  simp only [List.all_eq_true, List.any_eq_true] at h
  obtain ⟨r, _, h⟩ := h c hc
  exact bdOk_spec hC h h1 h2 hn u

/-- the size `th (2^e * lo)` in units of `2^(-P)` -/
noncomputable def yy (C : Con) (lo e : ℕ) : ℝ := (th lo + e * L 2) * C.D

theorem yy_add (e n : ℕ) : yy C lo (e + 3*n) = yy C lo e + n * (3 * L 2 * C.D) := by unfold yy; push_cast; ring

theorem yy_iv (hC : C.Ok lo hi) (e : ℕ) : ((C.iv 1 e).1 : ℝ) ≤ yy C lo e ∧ yy C lo e ≤ (C.iv 1 e).2 := by
  have h : Bl lo hi 1 e (1 * 2^e * lo) := ⟨le_refl _, Nat.mul_le_mul_left _ hC.le⟩
  obtain ⟨_, h1, h2⟩ := iv_In hC 0 (.inl rfl) h
  rw [th_two one_pos hC.pos] at h1 h2
  simp only [Nat.cast_one, L_one, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- the counter is in the state that the table gives -/
def OnTable (C : Con) (lo E v e : ℕ) (s : RS) : Prop :=
  ∃ c ∈ cells C, ∃ z, Inside C E c z v (yy C lo e) ∧ s.m = c.l + 6*z + 3*v ∧ s.p = c.p ∧ s.f = 1 ∧ s.e + 1 = e

theorem pair_on_table (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) (hT : tableOk C (cells C) E = true)
    (hR : rangeOk C (cells C) (cut0 C) = true) {l : List ℕ} {s : RS} {v e a b : ℕ}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (ht : OnTable C lo E v e s) (ha : Bl lo hi 3 e a) (hb : Bl lo hi 1 (e+2) b)
    (hqa : a % 2 = 0) (hqb : b % 2 = 0) (hc : ∃ c ∈ cells C, ∃ z, Inside C E c z v (yy C lo (e+3))) :
    ∃ s', RSt C.up lo hi m0 x0 (l ++ [a, b]) s' ∧ s.m < s'.m ∧ OnTable C lo E v (e+3) s' := by
  obtain ⟨c, hc1, z, ⟨i1, i2⟩, em, ep, ef, ee⟩ := ht
  obtain ⟨c', hc2, z', j1, j2⟩ := hc
  obtain ⟨a0, w, go, w1, w3, wp, ha0, _⟩ := h
  have D0 := C.D_pos
  unfold tableOk at hT
  simp only [List.all_eq_true] at hT
  have hT := hT c hc1
  split at hT
  · cases hT
  rename_i l2 p2 h2
  -- the blocks lie in the intervals of the table
  have hi0 : 0 < hi := lt_of_lt_of_le hC.pos hC.le
  have wB : th hi * C.D ≤ th lo * C.D + (C.B.2 - C.B.1) := by linarith [hC.B.1, hC.B.2]
  rw [ef] at ha0
  obtain ⟨a00, a1, a2⟩ := ha0.th hC.pos one_pos hC.le
  obtain ⟨b00, b1, b2⟩ := ha.th hC.pos (by norm_num) hC.le
  obtain ⟨c00, c1, c2⟩ := hb.th hC.pos one_pos hC.le
  have a1 := mul_le_mul_of_nonneg_right a1 D0.le
  have a2 := mul_le_mul_of_nonneg_right a2 D0.le
  have b1 := mul_le_mul_of_nonneg_right b1 D0.le
  have b2 := mul_le_mul_of_nonneg_right b2 D0.le
  have c1 := mul_le_mul_of_nonneg_right c1 D0.le
  have c2 := mul_le_mul_of_nonneg_right c2 D0.le
  push_cast at a1 a2 b1 b2 c1 c2
  rw [L_one] at a1 a2 c1 c2
  have ee' : (s.e:ℝ) = e - 1 := by rw [← ee]; push_cast; ring
  rw [ee'] at a1 a2
  obtain ⟨t1, t2⟩ := hC.two
  obtain ⟨u1, u2⟩ := hC.three
  have hK := hC.K hE hP
  unfold yy at i1 i2 j1 j2
  have k1 := rd2_sound hK (i := sh (C.K E) ((2*z+v : ℕ):ℤ) (c.lo + C.g E - C.two.2, c.hi - C.g E - C.two.1 + (C.B.2 - C.B.1)))
    (k := sh (C.K E) ((2*z+v : ℕ):ℤ) (c.lo + C.g E + C.three.1, c.hi - C.g E + C.three.2 + (C.B.2 - C.B.1)))
    (k' := sh (C.K E) ((2*z+v : ℕ):ℤ) (c.lo + C.g E + 2*C.two.1, c.hi - C.g E + 2*C.two.2 + (C.B.2 - C.B.1)))
    (q := 0) (a := a0) (b := a) (b' := b)
    ⟨a00, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith⟩
    ⟨b00, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith⟩
    ⟨c00, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith, by rw [Con.KD]; unfold sh; simp only [Con.KD]; push_cast; linarith⟩
    hm w1 w3 wp hqa hqb (m' := l2 + 3*(2*z+v)) (p' := p2)
    (by rw [em, ep, show c.l + 6*z + 3*v = c.l + 3*(2*z+v) by ring, rd2_sh, h2]; rfl) []
  obtain ⟨w', go', r1, r2, r3, r4⟩ := k1
  -- the new cell
  unfold rangeOk at hR
  obtain ⟨n1, n2, n3⟩ := of_decide_eq_true hR
  rw [List.all_eq_true] at n3
  obtain ⟨p1, p2'⟩ := of_decide_eq_true (n3 c hc1)
  obtain ⟨q1, q2⟩ := of_decide_eq_true (n3 c' hc2)
  have n1 : (0:ℝ) < C.two.1 := by exact_mod_cast n1
  have n2 : (C.two.2:ℝ) < 2 * C.D := by exact_mod_cast n2
  have p1 : (cut0 C:ℝ) ≤ c.lo := by exact_mod_cast p1
  have p2' : (c.hi:ℝ) ≤ cut0 C + 6 * C.D := by exact_mod_cast p2'
  have q1 : (cut0 C:ℝ) ≤ c'.lo := by exact_mod_cast q1
  have q2 : (c'.hi:ℝ) ≤ cut0 C + 6 * C.D := by exact_mod_cast q2
  have g0 : (0:ℝ) ≤ C.g E := by unfold Con.g Prec.e; push_cast; positivity
  push_cast at j1 j2
  have s1 : (6*(z':ℝ) - 6*z) * C.D < 12 * C.D := by linarith
  have s2 : (-6:ℝ) * C.D < (6*(z':ℝ) - 6*z) * C.D := by linarith
  have s1 := lt_of_mul_lt_mul_right s1 D0.le
  have s2 := lt_of_mul_lt_mul_right s2 D0.le
  have s1' : (z':ℤ) - z < 2 := by have : ((z' - z : ℤ):ℝ) < (2:ℤ) := by push_cast; linarith
                                  exact_mod_cast this
  have s2' : -1 < (z':ℤ) - z := by have : ((-1:ℤ):ℝ) < ((z' - z : ℤ):ℝ) := by push_cast; linarith
                                   exact_mod_cast this
  obtain ⟨o1, o2⟩ := okAt_spec hT hc2 (d := z' - z) ⟨by omega, by omega⟩
    (y := (th lo + (e + 3) * L 2) * C.D - (6*z+3*v)*C.D) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨⟨l2 + 3*(2*z+v), p2, 1, e+2⟩, ⟨b, w', (go.app [a, b]).trans (by change Go C.up _ _ _ _ _ _ at go'; simpa using go'), r1, r2, r3, hb, .inl rfl⟩, r4,
    c', hc2, z', ⟨by unfold yy; push_cast; linarith, by unfold yy; push_cast; linarith⟩, by simp only; omega, o2, rfl, rfl⟩

theorem pairs_on_table (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) (hT : tableOk C (cells C) E = true)
    (hR : rangeOk C (cells C) (cut0 C) = true) {v : ℕ} (k : ℕ) {l r : List ℕ} {s : RS} {e : ℕ}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (ht : OnTable C lo E v e s) (hr : Cl lo hi 0 e k r)
    (hc : ∀ n ≤ k, ∃ c ∈ cells C, ∃ z, Inside C E c z v (yy C lo (e+3*n))) :
    ∃ s', RSt C.up lo hi m0 x0 (l ++ r) s' ∧ s.m ≤ s'.m ∧ OnTable C lo E v (e+3*k) s' := by
  induction k generalizing l r s e with
  | zero => cases hr; exact ⟨s, by simpa using h, le_refl _, ht⟩
  | succ k ih =>
    obtain ⟨a, b, r', rfl, ha, hb, qa, qb, hr⟩ := hr
    obtain ⟨s1, h1, m1, t1⟩ := pair_on_table hC hE hP hT hR h hm ht ha hb qa qb (hc 1 (by omega))
    obtain ⟨s2, h2, m2, t2⟩ := ih h1 (by omega) t1 hr (fun n hn => by
      rw [show e + 3 + 3*n = e + 3*(n+1) by ring]; exact hc _ (by omega))
    exact ⟨s2, by simpa using h2, by omega, by rw [show e + 3*(k+1) = e+3+3*k by ring]; exact t2⟩

theorem findCell_spec {cs : List Cell} {g : ℤ} {t : ℤ × ℤ} {v z : ℕ} {c : Cell} (h : findCell C cs g t v = some (z, c)) :
    c ∈ cs ∧ c.lo + g + (6*z+3*v)*C.D ≤ t.1 ∧ t.2 ≤ c.hi - g + (6*z+3*v)*C.D := by
  unfold findCell at h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  rename_i h'
  cases h
  have := List.find?_some h'
  exact ⟨List.mem_of_find?_eq_some h', of_decide_eq_true this⟩

theorem jump_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) (hT : tableOk C (cells C) E = true)
    (hR : rangeOk C (cells C) (cut0 C) = true) {cv : List (ℤ × ℤ)} {q k v e : ℕ} {l r : List ℕ} {s s' : RS}
    (h : RSt C.up lo hi m0 x0 l s) (hj : jump C cv (cells C) E s e q k v = some s') (hr : Cl lo hi q e k r) :
    RSt C.up lo hi m0 x0 (l ++ r) s' ∧ s.m ≤ s'.m := by
  unfold jump at hj
  simp only at hj
  split at hj
  swap
  · cases hj
  rename_i z c z' c' h1 h2
  split at hj
  swap
  · cases hj
  rename_i hh
  cases hj
  obtain ⟨rfl, hf, he, hm, em, ep, hcl, hok⟩ := hh
  obtain ⟨m1, a1, a2⟩ := findCell_spec h1
  obtain ⟨m2, b1, b2⟩ := findCell_spec h2
  have a1 : (c.lo:ℝ) + C.g E + (6*z+3*v)*C.D ≤ (C.iv 1 e).1 := by exact_mod_cast a1
  have a2 : ((C.iv 1 e).2:ℝ) ≤ c.hi - C.g E + (6*z+3*v)*C.D := by exact_mod_cast a2
  have b1 : (c'.lo:ℝ) + C.g E + (6*z'+3*v)*C.D ≤ (C.iv 1 (e+3*k)).1 := by exact_mod_cast b1
  have b2 : ((C.iv 1 (e+3*k)).2:ℝ) ≤ c'.hi - C.g E + (6*z'+3*v)*C.D := by exact_mod_cast b2
  obtain ⟨y1, y2⟩ := yy_iv hC e
  obtain ⟨x1, x2⟩ := yy_iv hC (e+3*k)
  have D0 := C.D_pos
  have g0 : (0:ℝ) ≤ C.g E := by unfold Con.g Prec.e; push_cast; positivity
  have hR' := hR
  unfold rangeOk at hR
  obtain ⟨n1, n2, n3⟩ := of_decide_eq_true hR
  rw [List.all_eq_true] at n3
  have rg : ∀ c ∈ cells C, (cut0 C:ℝ) ≤ c.lo ∧ (c.hi:ℝ) ≤ cut0 C + 6 * C.D := by
    intro c hc
    obtain ⟨p1, p2⟩ := of_decide_eq_true (n3 c hc)
    exact ⟨by exact_mod_cast p1, by exact_mod_cast p2⟩
  have n1 : (0:ℝ) < C.two.1 := by exact_mod_cast n1
  have L2 : 0 ≤ 3 * L 2 * C.D := by linarith [hC.two.1]
  obtain ⟨s', h', hm', c3, hc3, z3, ⟨i1, i2⟩, em', ep', ef', ee'⟩ := pairs_on_table hC hE hP hT hR' k h hm
    (⟨c, m1, z, ⟨by linarith, by linarith⟩, em, ep, hf, he⟩ : OnTable C lo E v e s) hr (by
      intro n hn
      have cl := clear_spec hC hcl y1 y2 hn
      rw [← yy_add] at cl
      refine inside_of_clear ?_ cl
      rw [yy_add]
      have : (0:ℝ) ≤ z := Nat.cast_nonneg z
      have : (0:ℝ) ≤ n * (3 * L 2 * C.D) := by positivity
      nlinarith [(rg c m1).1, mul_nonneg ‹(0:ℝ) ≤ z› D0.le])
  obtain ⟨p1, p2⟩ := rg c' m2
  obtain ⟨q1, q2⟩ := rg c3 hc3
  have g1 : (1:ℝ) ≤ C.g E := by
    have : (1:ℤ) ≤ C.g E := by
      unfold Con.g Prec.e
      have : (0:ℤ) < 2^((C.K E).P - (C.K E).E) := by positivity
      omega
    exact_mod_cast this
  have s1 : (6*(z3:ℝ) - 6*z') * C.D < 6 * C.D := by linarith
  have s2 : (-6:ℝ) * C.D < (6*(z3:ℝ) - 6*z') * C.D := by linarith
  have s1 := lt_of_mul_lt_mul_right s1 D0.le
  have s2 := lt_of_mul_lt_mul_right s2 D0.le
  have s1' : (z3:ℤ) - z' < 1 := by have : ((z3 - z' : ℤ):ℝ) < (1:ℤ) := by push_cast; linarith
                                   exact_mod_cast this
  have s2' : -1 < (z3:ℤ) - z' := by have : ((-1:ℤ):ℝ) < ((z3 - z' : ℤ):ℝ) := by push_cast; linarith
                                    exact_mod_cast this
  obtain ⟨o1, o2⟩ := okAt_spec hok hc3 (d := z3 - z') ⟨by omega, by omega⟩
    (y := yy C lo (e+3*k) - (6*z'+3*v)*C.D) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  have es : s' = ⟨c'.l + 6*z' + 3*v, c'.p, 1, e + 3*k - 1⟩ := by
    obtain ⟨m, p, f, e'⟩ := s'
    simp only at em' ep' ef' ee'
    subst ef'
    congr 1 <;> omega
  rw [es] at h' hm'
  exact ⟨h', hm'⟩

#print axioms jump_sound

end H97509

import Arith.Reader

/-! # Long stretches in one step -/

namespace H97509
open Real

variable {C : Con} {lo hi : ℕ} {m0 x0 : ℕ}

theorem farN_add' (n m p q : ℕ) : farN n m p q = ((farN n (m%3) p q).1 + 3*(m/3), (farN n (m%3) p q).2) := by
  conv_lhs => rw [show m = m%3 + 3*(m/3) by omega]
  exact farN_add ..

theorem farN_ge (n m p q : ℕ) : m ≤ (farN n m p q).1 := by
  induction n generalizing m p with
  | zero => exact le_refl _
  | succ n ih => exact le_trans (far_gt m p q).le (ih _ _)

theorem farJump_aux (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) (t0 : 0 ≤ C.two.2) (t3 : C.three.2 ≤ 2 * C.two.2)
    {q g p : ℕ} (J : ℕ) {k e : ℕ} {l r : List ℕ} {s : RS} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hf : s.f = 1)
    (he : s.e + 1 = e) (hp : s.p = p)
    (hu : farN 12 (s.m%3) p q = (s.m%3 + g, p)) (hg : g % 3 = 0)
    (hb : ∀ j < J, (C.iv 1 (e+18*(j+1))).2 + (C.K E).e ≤ (s.m + g*j : ℕ) * C.D) (hr : Cl lo hi q e (6*J + k) r) :
    ∃ r1 r2, r = r1 ++ r2 ∧ Cl lo hi q (e+18*J) k r2 ∧ RSt C.up lo hi m0 x0 (l ++ r1) ⟨s.m + g*J, p, 1, e + 18*J - 1⟩ := by
  induction J generalizing e l r s with
  | zero =>
    refine ⟨[], r, rfl, by simpa using hr, ?_⟩
    obtain ⟨m, p', f, e'⟩ := s
    simp only at hf he hp
    subst hf he hp
    simpa using h
  | succ J ih =>
    have b0 := hb 0 (by omega)
    obtain ⟨r1, r2, rfl, c, h1⟩ := far_block hC hE hP t0 t3 6 (k := 6*J + k) h hm hf he (by simpa using b0)
      (by rw [show 6 + (6*J+k) = 6*(J+1)+k by ring]; exact hr)
    rw [show 2*6 = 12 from rfl, hp, farN_add', hu] at h1
    have e1 : s.m%3 + g + 3*(s.m/3) = s.m + g := by omega
    simp only [e1] at h1
    obtain ⟨r3, r4, rfl, c', h2⟩ := ih (e := e + 3*6) h1 (by simp only; omega) rfl (by simp only; omega) rfl
      (by simp only; rw [show (s.m+g)%3 = s.m%3 by omega]; exact hu)
      (by
        intro j hj
        have := hb (j+1) (by omega)
        rw [show e + 3*6 + 18*(j+1) = e + 18*(j+1+1) by ring]
        simp only
        rw [show s.m + g + g*j = s.m + g*(j+1) by ring]; exact this) c
    refine ⟨r1 ++ r3, r4, by simp, by rw [show e + 18*(J+1) = e+3*6+18*J by ring]; exact c', ?_⟩
    rw [show e + 18*(J+1) - 1 = e+3*6+18*J - 1 by omega, show s.m + g*(J+1) = s.m + g + g*J by ring, ← List.append_assoc]
    exact h2

theorem farJump_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {q J k e : ℕ} {l r : List ℕ} {s s' : RS}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hj : farJump C E s e q J = some s') (hr : Cl lo hi q e (6*J + k) r) :
    ∃ r1 r2, r = r1 ++ r2 ∧ Cl lo hi q (e+18*J) k r2 ∧ RSt C.up lo hi m0 x0 (l ++ r1) s' ∧ s.m ≤ s'.m := by
  unfold farJump at hj
  simp only at hj
  split at hj
  swap
  · cases hj
  rename_i c
  cases hj
  obtain ⟨t0, t3, hf, he, hJ, hu, hg, b1, b2⟩ := c
  have g0 := farN_ge 12 (s.m%3) s.p q
  generalize hG : (farN 12 (s.m % 3) s.p q).1 - s.m % 3 = g at *
  have hu' : farN 12 (s.m%3) s.p q = (s.m%3 + g, s.p) := by
    apply Prod.ext
    · simp only; omega
    · exact hu
  obtain ⟨r1, r2, e1, e2, e3⟩ := farJump_aux hC hE hP t0 t3 J h hm hf he rfl hu' hg (by
    intro j hj
    rw [iv_snd] at b1 b2 ⊢
    push_cast [Nat.cast_sub hJ] at b1 b2 ⊢
    generalize (C.iv 1 0).2 = i0 at *
    have hj' : (j:ℤ) ≤ J - 1 := by omega
    have hj0 : (0:ℤ) ≤ j := by omega
    rcases le_total (18 * C.two.2) (g * C.D) with hc | hc
    · nlinarith [mul_le_mul_of_nonneg_left hc hj0]
    · nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hj')]) hr
  exact ⟨r1, r2, e1, e2, e3, by simp only; omega⟩

/-! ### The table -/

theorem cells_head (b : ℤ) (l : List (ℤ × ℤ × ℤ × ℕ × ℕ)) (r : ℤ × ℤ × ℤ × ℕ × ℕ) : ∃ c ∈ cellsAux C b (r :: l), c.lo = cut C r := by
  cases l with
  | nil => exact ⟨_, List.mem_cons_self, rfl⟩
  | cons r' l => exact ⟨_, List.mem_cons_self, rfl⟩

/-- the cells cover a whole turn, and end where a cell begins -/
theorem cells_cover (b : ℤ) (x : ℝ) (l : List (ℤ × ℤ × ℤ × ℕ × ℕ)) (r : ℤ × ℤ × ℤ × ℕ × ℕ) (h1 : (cut C r : ℝ) ≤ x) (h2 : x ≤ b) :
    ∃ c ∈ cellsAux C b (r :: l), (c.lo:ℝ) ≤ x ∧ x ≤ c.hi ∧ (c.hi = b ∨ ∃ c' ∈ cellsAux C b (r :: l), c.hi = c'.lo) := by
  induction l generalizing r with
  | nil => exact ⟨_, List.mem_cons_self, h1, h2, .inl rfl⟩
  | cons r1 l ih =>
    rcases le_total x (cut C r1) with h3 | h3
    · obtain ⟨c, hc, e⟩ := cells_head (C := C) b l r1
      exact ⟨_, List.mem_cons_self, h1, h3, .inr ⟨c, List.mem_cons_of_mem _ hc, e.symm⟩⟩
    · obtain ⟨c, hc, a1, a2, a3⟩ := ih r1 h3
      exact ⟨c, List.mem_cons_of_mem _ hc, a1, a2, a3.imp id fun ⟨c', hc', e⟩ => ⟨c', List.mem_cons_of_mem _ hc', e⟩⟩

theorem cells_cover' {x : ℝ} (h1 : (cut0 C : ℝ) ≤ x) (h2 : x ≤ cut0 C + 6 * C.D) :
    ∃ c ∈ cells C, (c.lo:ℝ) ≤ x ∧ x ≤ c.hi ∧ (c.hi = cut0 C + 6 * C.D ∨ ∃ c' ∈ cells C, c.hi = c'.lo) := by
  unfold cells
  exact cells_cover _ x _ (9, -1, 0, 10, 1) h1 (by push_cast; exact h2)

theorem cut0_mem : ∃ c ∈ cells C, c.lo = cut0 C := by
  unfold cells
  exact cells_head _ _ (9, -1, 0, 10, 1)

/-- `y` (in units of `2^(-P)`) is well inside the cell `c`, moved by `z` turns and `v` half turns -/
def Inside (C : Con) (E : ℕ) (c : Cell) (z v : ℕ) (y : ℝ) : Prop :=
  (c.lo:ℝ) + C.g E + (6*z + 3*v) * C.D ≤ y ∧ y ≤ c.hi - C.g E + (6*z + 3*v) * C.D

/-- away from all cuts, a size is well inside a cell -/
theorem inside_of_clear {E v : ℕ} {y : ℝ} (hy : (cut0 C : ℝ) + 3 * v * C.D ≤ y)
    (h : ∀ c ∈ cells C, ∀ u : ℤ, (C.g E : ℝ) < |y - c.lo - u * C.D|) : ∃ c ∈ cells C, ∃ z, Inside C E c z v y := by
  have D0 := C.D_pos
  set w := (y - 3*v*C.D - cut0 C) / (6 * C.D) with hw
  have w0 : 0 ≤ w := div_nonneg (by linarith) (by positivity)
  have hwe : w * (6 * C.D) = y - 3*v*C.D - cut0 C := by rw [hw]; field_simp
  obtain ⟨f1, f2⟩ := (⟨Nat.floor_le w0, Nat.lt_floor_add_one w⟩ : (⌊w⌋₊:ℝ) ≤ w ∧ w < ⌊w⌋₊ + 1)
  generalize ⌊w⌋₊ = z at f1 f2
  have g1 := mul_le_mul_of_nonneg_right f1 (by positivity : (0:ℝ) ≤ 6 * C.D)
  have g2 := mul_le_mul_of_nonneg_right f2.le (by positivity : (0:ℝ) ≤ 6 * C.D)
  obtain ⟨c, hc, a1, a2, a3⟩ := cells_cover' (C := C) (x := y - (6*z+3*v)*C.D) (by linarith) (by linarith)
  refine ⟨c, hc, z, ?_, ?_⟩
  · have := h c hc (6*z+3*v)
    push_cast at this
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  · obtain ⟨c', hc', u, hu⟩ : ∃ c' ∈ cells C, ∃ u : ℤ, (c.hi:ℝ) = c'.lo + u * C.D := by
      rcases a3 with e | ⟨c', hc', e⟩
      · obtain ⟨c', hc', e'⟩ := cut0_mem (C := C)
        exact ⟨c', hc', 6, by rw [e, e']; push_cast; ring⟩
      · exact ⟨c', hc', 0, by rw [e]; simp⟩
    have := h c' hc' (u + 6*z+3*v)
    push_cast at this
    rw [abs_of_nonpos (by linarith)] at this
    linarith

theorem okAt_spec {cs : List Cell} {E p : ℕ} {a b l : ℤ} (h : okAt C cs E a b l p = true) {c : Cell} (hc : c ∈ cs) {d : ℤ}
    (hd : -1 ≤ d ∧ d ≤ 2) {y : ℝ} (h1 : (a:ℝ) ≤ y) (h2 : y ≤ b) (h3 : (c.lo:ℝ) + C.g E + 6*d*C.D ≤ y)
    (h4 : y ≤ c.hi - C.g E + 6*d*C.D) : l = c.l + 6*d ∧ p = c.p := by
  unfold okAt at h
  rw [List.all_eq_true] at h
  have := h c hc
  rw [List.all_eq_true] at this
  have := of_decide_eq_true (this d (by simp; omega))
  rcases this with h' | h' | h'
  · have h' : (b:ℝ) < c.lo + C.g E + 6*d*C.D := by exact_mod_cast h'
    linarith
  · have h' : (c.hi:ℝ) - C.g E + 6*d*C.D < a := by exact_mod_cast h'
    linarith
  · exact h'

end H97509

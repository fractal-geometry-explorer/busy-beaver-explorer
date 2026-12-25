import Arith.Chain
import Arith.Last

/-! # From the state after the oversized block is pushed to the halt -/

namespace H97509
open Real

variable {C : Con} {lo hi : ℕ}

theorem cl_split {q : ℕ} : ∀ {a b e : ℕ} {l : List ℕ}, Cl lo hi q e (a+b) l → ∃ l1 l2, l = l1 ++ l2 ∧ Cl lo hi q e a l1 ∧ Cl lo hi q (e+3*a) b l2
  | 0, b, e, l, h => ⟨[], l, rfl, rfl, by simpa using h⟩
  | a+1, b, e, l, h => by
    rw [show a + 1 + b = a + b + 1 by omega] at h
    obtain ⟨c, d, l', rfl, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨l1, l2, rfl, g1, g2⟩ := cl_split h5
    exact ⟨c :: d :: l1, l2, rfl, ⟨c, d, l1, rfl, h1, h2, h3, h4, g1⟩, by rwa [show e + 3*(a+1) = e + 3 + 3*a by ring]⟩

theorem cl_last {q : ℕ} : ∀ {k e : ℕ} {l : List ℕ}, Cl lo hi q e (k+1) l → ∃ l' b, l = l' ++ [b] ∧ Bl lo hi 1 (e+3*k+2) b
  | 0, e, l, h => by
    obtain ⟨c, d, l', rfl, h1, h2, h3, h4, h5⟩ := h
    cases h5; exact ⟨[c], d, rfl, h2⟩
  | k+1, e, l, h => by
    obtain ⟨c, d, l', rfl, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨l1, b, rfl, g⟩ := cl_last h5
    exact ⟨c :: d :: l1, b, rfl, by rwa [show e + 3*(k+1) + 2 = e + 3 + 3*k + 2 by ring]⟩

/-! ### The window -/

/-- a block of size `f 2^(E0+r) B`, with `E0 log 2 = 3 z + d` -/
def sint (C : Con) (d : ℤ × ℤ) (f r : ℕ) : ℤ × ℤ := ((C.iv f r).1 + d.1, (C.iv f r).2 + d.2)

theorem iv_bounds (hC : C.Ok lo hi) {f : ℕ} (r : ℕ) (hf : f = 1 ∨ f = 3 ∨ f = 7) :
    ((C.iv f r).1 : ℝ) ≤ (th lo + r * L 2 + L f) * C.D ∧ (th hi + r * L 2 + L f) * C.D ≤ (C.iv f r).2 := by
  have e0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have t1 := mul_le_mul_of_nonneg_left hC.two.1 e0
  have t2 := mul_le_mul_of_nonneg_left hC.two.2 e0
  obtain ⟨b1, b2⟩ := hC.B
  obtain ⟨u1, u2⟩ := hC.three
  obtain ⟨w1, w2⟩ := hC.seven
  constructor <;> unfold Con.iv <;> rcases hf with rfl | rfl | rfl <;>
    simp only [ite_true, OfNat.ofNat_ne_one, ite_false, Nat.reduceEqDiff, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero] <;>
    push_cast <;> (try rw [L_one]) <;> nlinarith

/-- `E0 log 2 = 3 z + d` -/
def Shift (C : Con) (E0 z : ℕ) (d : ℤ × ℤ) : Prop := (d.1 : ℝ) ≤ (E0 * L 2 - 3 * z) * C.D ∧ (E0 * L 2 - 3 * z) * C.D ≤ d.2

theorem sint_In (hC : C.Ok lo hi) (E : ℕ) {E0 z : ℕ} {d : ℤ × ℤ} (h : Shift C E0 z d) {f r a : ℕ} (hf : f = 1 ∨ f = 3 ∨ f = 7)
    (hb : Bl lo hi f (E0+r) a) : In (C.K E) (sh (C.K E) z (sint C d f r)) a := by
  obtain ⟨h0, h1, h2⟩ := hb.th hC.pos (by omega) hC.le
  have D0 := C.D_pos
  obtain ⟨i1, i2⟩ := iv_bounds hC r hf
  obtain ⟨d1, d2⟩ := h
  have h1' := mul_le_mul_of_nonneg_right h1 D0.le
  have h2' := mul_le_mul_of_nonneg_right h2 D0.le
  push_cast at h1' h2'
  refine ⟨h0, ?_, ?_⟩ <;> rw [Con.KD] <;> unfold sh sint <;> rw [Con.KD] <;> push_cast <;> nlinarith

def kcl (C : Con) (d : ℤ × ℤ) (q : ℕ) : ℕ → ℕ → List (ℕ × (ℤ × ℤ))
  | _, 0 => []
  | r, k+1 => (q, sint C d 3 r) :: (q, sint C d 1 (r+2)) :: kcl C d q (r+3) k

/-- segments whose exponents count from `E0` -/
def ksOf (C : Con) (d : ℤ × ℤ) (E0 : ℕ) : List Seg → Option (List (ℕ × (ℤ × ℤ)))
  | [] => some []
  | .one f e q :: ss => if E0 ≤ e ∧ (f = 1 ∨ f = 3 ∨ f = 7) then (ksOf C d E0 ss).map ((q, sint C d f (e-E0)) :: ·) else none
  | .climb e k q :: ss => if E0 ≤ e then (ksOf C d E0 ss).map (kcl C d q (e-E0) k ++ ·) else none

theorem Fits.append {K : Prec} {z : ℕ} {ks' : List (ℕ × (ℤ × ℤ))} {l' : List ℕ} (h' : Fits K z ks' l') : ∀ {ks : List (ℕ × (ℤ × ℤ))} {l : List ℕ}, Fits K z ks l →
    Fits K z (ks ++ ks') (l ++ l')
  | [], l, h => by cases h; exact h'
  | (q, i) :: ks, l, h => by
    obtain ⟨b, l1, rfl, h1, h2, h3⟩ := h
    exact ⟨b, l1 ++ l', rfl, h1, h2, Fits.append h' h3⟩

theorem kcl_fits (hC : C.Ok lo hi) (E : ℕ) {E0 z : ℕ} {d : ℤ × ℤ} (h : Shift C E0 z d) {q : ℕ} : ∀ {k r : ℕ} {l : List ℕ}, Cl lo hi q (E0+r) k l →
    Fits (C.K E) z (kcl C d q r k) l
  | 0, _, _, hl => by cases hl; rfl
  | k+1, r, l, hl => by
    obtain ⟨a, b, l', rfl, h1, h2, h3, h4, h5⟩ := hl
    exact ⟨a, _, rfl, sint_In hC E h (by simp) h1, h3, b, _, rfl, sint_In hC E h (by simp) (by rwa [← Nat.add_assoc]), h4,
      kcl_fits hC E h (by rwa [← Nat.add_assoc])⟩

theorem ksOf_fits (hC : C.Ok lo hi) (E : ℕ) {E0 z : ℕ} {d : ℤ × ℤ} (h : Shift C E0 z d) : ∀ {ss : List Seg} {ks : List (ℕ × (ℤ × ℤ))} {l : List ℕ},
    ksOf C d E0 ss = some ks → Qs lo hi ss l → Fits (C.K E) z ks l
  | [], ks, l, e, hq => by cases e; cases hq; rfl
  | .one f e q :: ss, ks, l, he, hq => by
    obtain ⟨b, l', rfl, h1, h2, h3⟩ := hq
    unfold ksOf at he
    split at he
    swap
    · cases he
    rename_i c
    obtain ⟨ks', h4, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨b, l', rfl, sint_In hC E h c.2 (by rwa [Nat.add_sub_cancel' c.1]), h2, ksOf_fits hC E h h4 h3⟩
  | .climb e k q :: ss, ks, l, he, hq => by
    obtain ⟨l1, l2, rfl, h1, h3⟩ := hq
    unfold ksOf at he
    split at he
    swap
    · cases he
    rename_i c
    obtain ⟨ks', h4, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Fits.append (ksOf_fits hC E h h4 h3) (kcl_fits hC E h (by rwa [Nat.add_sub_cancel' c]))

/-! ### Parity -/

def spar : List Seg → ℕ
  | [] => 0
  | .one _ _ q :: ss => q + spar ss
  | .climb _ _ _ :: ss => spar ss

theorem cl_even {q : ℕ} : ∀ {k e : ℕ} {l : List ℕ}, Cl lo hi q e k l → l.sum % 2 = 0
  | 0, _, _, h => by cases h; rfl
  | k+1, e, l, h => by
    obtain ⟨a, b, l', rfl, _, _, h3, h4, h5⟩ := h
    have := cl_even h5
    simp only [List.sum_cons]; omega

theorem qs_par : ∀ {ss : List Seg} {l : List ℕ}, Qs lo hi ss l → l.sum % 2 = spar ss % 2
  | [], _, h => by cases h; rfl
  | .one f e q :: ss, l, h => by
    obtain ⟨b, l', rfl, _, h2, h3⟩ := h
    have := qs_par h3
    simp only [List.sum_cons, spar]; omega
  | .climb e k q :: ss, l, h => by
    obtain ⟨l1, l2, rfl, h1, h3⟩ := h
    have := qs_par h3
    have := cl_even h1
    simp only [List.sum_append, spar]; omega

theorem qs_split {ss' : List Seg} : ∀ {ss : List Seg} {l : List ℕ}, Qs lo hi (ss ++ ss') l → ∃ l1 l2, l = l1 ++ l2 ∧ Qs lo hi ss l1 ∧ Qs lo hi ss' l2
  | [], l, h => ⟨[], l, rfl, rfl, h⟩
  | .one f e q :: ss, l, h => by
    obtain ⟨b, l', rfl, h1, h2, h3⟩ := h
    obtain ⟨l1, l2, rfl, g1, g2⟩ := qs_split h3
    exact ⟨b :: l1, l2, rfl, ⟨b, l1, rfl, h1, h2, g1⟩, g2⟩
  | .climb e k q :: ss, l, h => by
    obtain ⟨l0, l', rfl, h1, h3⟩ := h
    obtain ⟨l1, l2, rfl, g1, g2⟩ := qs_split h3
    exact ⟨l0 ++ l1, l2, by simp, ⟨l0, l1, rfl, h1, g1⟩, g2⟩

/-- the numbers of the window -/
structure Win where
  a1 : ℕ
  n1 : ℕ
  a2 : ℕ
  n2 : ℕ

/-- everything that is checked about the window: `k1` even pairs of blocks, starting at exponent `E0`, have caught up with the bound `g` -/
def winOk (C : Con) (E : ℕ) (W : Win) (z : ℕ) (d : ℤ × ℤ) (κ g k1 : ℕ) (ks : List (ℕ × (ℤ × ℤ))) (i : ℤ × ℤ) : Bool :=
  let K := C.K E
  match ks with
  | [] => false
  | ky :: ks => match wrun0 K (ky :: ks) (wstart W.a1 W.n1), wrun K ks (wstart W.a2 W.n2) with
    | some S1, some S2 =>
      wend K z κ i S1 && wend K z κ i S2 && decide (
        ((g + 4*k1 : ℕ) : ℤ) * C.D ≤ C.B.1 + d.1 + (3*z+12) * C.D ∧
        C.B.2 + d.2 + 12 * C.D < (W.a1 + W.n1 : ℕ) * C.D ∧
        (sint C d 3 0).2 + 12 * C.D < (W.a2 + W.n2 : ℕ) * C.D ∧
        (W.a1 + 1 : ℕ) * C.D + K.e + C.two.2 ≤ C.B.1 + d.1 ∧
        (W.a2 + 1 : ℕ) * C.D + K.e ≤ (sint C d 3 0).1 ∧
        2*E + 40 ≤ W.a1 + 3*z ∧ 2*E + 40 ≤ W.a2 + 3*z)
    | _, _ => false

variable {Dead : Nums → Prop}

/-- **The end.**  `q0` are blocks with ratios and a bound for the level; then `k1` pairs, the window, and the fatal block `F`. -/
theorem finish_dead (H : Rules Dead) (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {W : Win} {E0 z k1 k2 κ g : ℕ} {d : ℤ × ℤ} (hd : Shift C E0 z d)
    {sb : List Seg} {fF eF : ℕ} {ks : List (ℕ × (ℤ × ℤ))}
    (hks : ksOf C d E0 (.climb E0 (k2+1) 0 :: sb) = some ks) (hF : E0 ≤ eF ∧ (fF = 1 ∨ fF = 3 ∨ fF = 7))
    (hw : winOk C E W z d κ g (k1+1) ks (sint C d fF (eF-E0)) = true)
    {m x j f F N : ℕ} {q0 qa qb l : List ℕ} {g0 : ℝ} {e : ℕ} (he : e + 3*(k1+1) = E0) (hJ : J g0 m x j) (hg : Grs g0 (f :: q0) g)
    {t : ℕ} (hf1 : 1 ≤ f) (hf2 : 100 * f ≤ cn t * v m) (hf3 : t = 2 → Far f) (hc : Tn t f (q0 ++ (qa ++ qb))) (ha : Cl lo hi 0 e (k1+1+(k2+1)) qa) (hb : Qs lo hi sb qb) (hF' : Bl lo hi fF eF F)
    (hκ : (m + x + v (m+1) + ((f+j) + q0.sum + qa.sum + qb.sum)) % 2 = κ) :
    Dead ⟨m, x, (f+j) :: (q0 ++ (qa ++ qb)) ++ F :: l, N⟩ := by
  obtain ⟨c1, c2, rfl, hc1, hc2⟩ := cl_split ha
  rw [he] at hc2
  have hfit := ksOf_fits hC E hd hks (l := c2 ++ qb) ⟨c2, qb, rfl, hc2, hb⟩
  have hFI := sint_In hC E hd hF.2 (a := F) (r := eF - E0) (by rwa [Nat.add_sub_cancel' hF.1])
  have hK := hC.K hE hP
  obtain ⟨y, y2, c3, rfl, hy, -⟩ := hc2
  have hyI := sint_In hC E hd (f := 3) (r := 0) (a := y) (by simp) hy
  obtain ⟨c0, b, rfl, hb1⟩ := cl_last hc1
  rw [show e + 3*k1 + 2 = E0 - 1 by omega] at hb1
  unfold winOk at hw
  simp only at hw
  split at hw
  · cases hw
  rename_i ky ks'
  split at hw
  swap
  · cases hw
  rename_i S1 S2 r1 r2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨w1, w2⟩, t1, t2, t3, t4, t5, t6, t7⟩ := hw
  have D0 := C.D_pos
  obtain ⟨d1, d2⟩ := hd
  obtain ⟨B1, B2⟩ := hC.B
  -- the bound
  have hle : (max ((g:ℝ) + 4 * ((k1+1 : ℕ):ℝ)) (Hh hi (e+3*(k1+1)))) = Hh hi E0 := by
    rw [he]
    refine max_eq_right (le_of_mul_le_mul_right ?_ D0)
    have t1' : (((g + 4*(k1+1) : ℕ) : ℤ) * C.D : ℝ) ≤ C.B.1 + d.1 + (3*z+12) * C.D := by exact_mod_cast t1
    have m1 := th_mono hC.pos hC.le
    have m2 := mul_le_mul_of_nonneg_right m1 D0.le
    unfold Hh; push_cast at t1' ⊢; nlinarith
  have hg' : Grs g0 (f :: (q0 ++ (c0 ++ [b]))) (Hh hi E0) := by
    have := hg.trans (cl_grs hC.pos hC.le hc1)
    rw [hle] at this
    simpa using this
  have lastq : (f :: (q0 ++ (c0 ++ [b]))).getLast (by simp) = b := by simp
  have key := last_sound H hK (K := C.K E) (m := m) (x := x) (j := j) (f := f) (y := y) (F := F) (q := q0 ++ (c0 ++ [b])) (bs := y2 :: c3 ++ qb)
    (g := g0) (g' := Hh hi E0) (z := z) (a1 := W.a1) (n1 := W.n1) (a2 := W.a2) (n2 := W.n2) (κ := κ) (ky := ky) (ks := ks')
    (i := sint C d fF (eF-E0)) (S1 := S1) (S2 := S2) hJ hg' hf1 hf2 hf3
    (by
      have : q0 ++ (c0 ++ [b] ++ y :: y2 :: c3 ++ qb) = (q0 ++ (c0 ++ [b]) ++ [y]) ++ (y2 :: c3 ++ qb) := by simp
      rw [this] at hc
      exact hc.app)
    (by simpa using hfit) hFI r1 r2 w1 w2 ?_ ?_ ?_ ?_ t6 t7 (by rw [← hκ]; simp only [List.sum_append, List.sum_cons, List.sum_nil, List.cons_append]; congr 1; omega) l N
  · simpa using key
  · -- the last block before the window
    rw [lastq]
    obtain ⟨b0, b1, _⟩ := hb1.th hC.pos one_pos hC.le
    rw [Nat.cast_one, L_one] at b1
    have h2 := hC.two.2
    refine lt_of_lt_of_le (by omega) (gt_v (E := E) (a := b) (l := W.a1 + 3*z + 1) hE (by omega) b0 (le_of_mul_le_mul_right ?_ D0))
    have t4' : (((W.a1 + 1 : ℕ):ℤ) * C.D + (C.K E).e + C.two.2 : ℝ) ≤ C.B.1 + d.1 := by exact_mod_cast t4
    rw [Prec.e_eq (K := C.K E) hP, Con.KD] at t4'
    have b1' := mul_le_mul_of_nonneg_right b1 D0.le
    have e1 : ((E0 - 1 : ℕ):ℝ) = E0 - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e1] at b1'
    change _ ≤ _
    have e3 : ep (C.K E).E = ep E := rfl
    rw [e3] at t4'
    push_cast at t4' ⊢; nlinarith
  · rw [lastq]
    refine lt_of_lt_of_le (b := y) ?_ (by omega)
    have := gt_level hK hyI (l := W.a2 + 3*z + 1) (by show 2*E+40 ≤ _; omega) (by
      rw [Con.KD]; unfold sh; rw [Con.KD]; push_cast at t5 ⊢; linarith)
    omega
  · refine lt_of_mul_lt_mul_right ?_ D0.le
    have t2' : (C.B.2 + d.2 + 12 * C.D : ℝ) < ((W.a1 + W.n1 : ℕ):ℤ) * C.D := by exact_mod_cast t2
    unfold Hh; push_cast at t2' ⊢; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ D0.le
    have t3' : ((sint C d 3 0).2 + 12 * C.D : ℝ) < ((W.a2 + W.n2 : ℕ):ℤ) * C.D := by exact_mod_cast t3
    have h := hyI.2.2
    rw [Con.KD] at h; unfold sh at h; rw [Con.KD] at h
    push_cast at t3' h ⊢; nlinarith

#print axioms finish_dead

end H97509

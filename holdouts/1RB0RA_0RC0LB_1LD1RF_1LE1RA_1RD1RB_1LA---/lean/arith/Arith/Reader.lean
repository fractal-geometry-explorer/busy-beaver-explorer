import Arith.Stretch
import Arith.Spec

/-! # The reader is right

`RSt`: the counter has come to a state `s : RS`.  `rdOne_sound`, `rdPair_sound`: blocks one by one; `farJump_sound`: far below
the level; `jump_sound`: long stretches of even blocks. -/

namespace H97509
open Real

variable {C : Con} {lo hi : ℕ}

/-- the constants are right, for blocks `f * 2^e * B` with `B` between `lo` and `hi` -/
structure Con.Ok (C : Con) (lo hi : ℕ) : Prop where
  pos : 0 < lo
  le : lo ≤ hi
  two : (C.two.1 : ℝ) ≤ L 2 * C.D ∧ L 2 * C.D ≤ C.two.2
  three : (C.three.1 : ℝ) ≤ L 3 * C.D ∧ L 3 * C.D ≤ C.three.2
  seven : (C.seven.1 : ℝ) ≤ L 7 * C.D ∧ L 7 * C.D ≤ C.seven.2
  B : (C.B.1 : ℝ) ≤ th lo * C.D ∧ th hi * C.D ≤ C.B.2

theorem Con.KD (C : Con) (E : ℕ) : (C.K E).D = C.D := rfl

theorem Con.Ok.K (h : C.Ok lo hi) {E : ℕ} (h1 : 3 ≤ E) (h2 : E ≤ C.P) : (C.K E).Ok := ⟨⟨h1, h2⟩, h.two⟩

theorem Con.D_pos (C : Con) : (0:ℝ) < C.D := by unfold Con.D; push_cast; positivity

theorem L_pow (e : ℕ) : L (2^e) = e * L 2 := by unfold L; rw [Real.logb_pow]

theorem th_two {f e a : ℕ} (hf : 0 < f) (ha : 0 < a) : th (f * 2^e * a) = th a + e * L 2 + L f := by
  rw [mul_assoc, th_mul hf (by positivity), show (2^e * a) = ((2^e : ℕ)) * a from rfl, th_mul (by positivity) ha]
  push_cast; rw [L_pow]

/-- real bounds for a block -/
theorem Bl.th (hl : 0 < lo) {f e a : ℕ} (hf : 0 < f) (h : Bl lo hi f e a) (hle : lo ≤ hi) :
    0 < a ∧ th lo + e * L 2 + L f ≤ H97509.th a ∧ H97509.th a ≤ H97509.th hi + e * L 2 + L f := by
  have h0 : 0 < f * 2^e * lo := by positivity
  have ha : 0 < a := lt_of_lt_of_le h0 h.1
  exact ⟨ha, by rw [← th_two hf hl]; exact th_mono h0 h.1, by rw [← th_two hf (by omega)]; exact th_mono ha h.2⟩

theorem L_one : L 1 = 0 := by unfold L; simp

theorem iv_In (hC : C.Ok lo hi) (E : ℕ) {f e a : ℕ} (hf : f = 1 ∨ f = 3 ∨ f = 7) (h : Bl lo hi f e a) :
    In (C.K E) (C.iv f e) a := by
  obtain ⟨h0, h1, h2⟩ := h.th hC.pos (by omega) hC.le
  have D0 := C.D_pos
  have h1' := mul_le_mul_of_nonneg_right h1 D0.le
  have h2' := mul_le_mul_of_nonneg_right h2 D0.le
  have e0 : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have t1 := mul_le_mul_of_nonneg_left hC.two.1 e0
  have t2 := mul_le_mul_of_nonneg_left hC.two.2 e0
  obtain ⟨b1, b2⟩ := hC.B
  obtain ⟨u1, u2⟩ := hC.three
  obtain ⟨w1, w2⟩ := hC.seven
  refine ⟨h0, ?_, ?_⟩ <;> rw [Con.KD] <;> unfold Con.iv <;> rcases hf with rfl | rfl | rfl <;>
    simp only [ite_true, OfNat.ofNat_ne_one, ite_false, Nat.reduceEqDiff, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero] <;>
    push_cast at h1' h2' <;> (try rw [L_one] at h1' h2') <;> nlinarith

/-- the counter has read `l` and is at `s` -/
def RSt (u : Bool) (lo hi m0 x0 : ℕ) (l : List ℕ) (s : RS) : Prop :=
  ∃ a c, Go u m0 x0 l s.m (a+c) [] ∧ 1 ≤ c ∧ c ≤ 3 ∧ (a+c) % 2 = s.p ∧ Bl lo hi s.f s.e a ∧ (s.f = 1 ∨ s.f = 3 ∨ s.f = 7)

variable {m0 x0 : ℕ}

theorem rdOne_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {l : List ℕ} {s s' : RS} {f e q b : ℕ}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hr : rdOne C E s f e q = some s') (hb : Bl lo hi f e b) (hq : b % 2 = q) :
    RSt C.up lo hi m0 x0 (l ++ [b]) s' ∧ s.m < s'.m := by
  obtain ⟨a, c, g, h1, h3, hp, ha, hf⟩ := h
  unfold rdOne at hr
  split at hr
  · cases hr
  rename_i hf'
  rw [not_not] at hf'
  split at hr
  · cases hr
  rename_i m p h0
  cases hr
  obtain ⟨c', g', r1, r2, r3, r4⟩ := rd_sound (hC.K hE hP) (iv_In hC E hf ha) (iv_In hC E hf' hb) hm h1 h3 hp hq h0 []
  exact ⟨⟨b, c', (g.app [b]).trans g', r1, r2, r3, hb, hf'⟩, r4⟩

theorem rdPair_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {l : List ℕ} {s s' : RS} {e q a b : ℕ}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hr : rdPair C E s e q = some s') (ha : Bl lo hi 3 e a) (hb : Bl lo hi 1 (e+2) b)
    (hqa : a % 2 = q) (hqb : b % 2 = q) : RSt C.up lo hi m0 x0 (l ++ [a, b]) s' ∧ s.m < s'.m := by
  unfold rdPair at hr
  split at hr
  · cases hr
  rename_i s1 h0
  obtain ⟨h1, l1⟩ := rdOne_sound hC hE hP h hm h0 ha hqa
  obtain ⟨h2, l2⟩ := rdOne_sound hC hE hP h1 (by omega) hr hb hqb
  exact ⟨by simpa using h2, by omega⟩

/-! ### Far below the level -/

theorem far_add (m p q z : ℕ) : far (m + 3*z) p q = ((far m p q).1 + 3*z, (far m p q).2) := by
  unfold far
  rw [pv_add, show m + 3*z + 1 = m + 1 + 3*z by omega, pv_add]
  split_ifs <;> simp <;> omega

theorem farN_add (n m p q z : ℕ) : farN n (m + 3*z) p q = ((farN n m p q).1 + 3*z, (farN n m p q).2) := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih => simp only [farN]; rw [far_add]; exact ih _ _

theorem far_gt (m p q : ℕ) : m < (far m p q).1 := by unfold far; split_ifs <;> simp

theorem rdOne_far {E : ℕ} {s : RS} {f e q : ℕ} (hf : f = 1 ∨ f = 3 ∨ f = 7) (h1 : (C.iv s.f s.e).2 + (C.K E).e ≤ s.m * C.D)
    (h2 : (C.iv f e).2 + (C.K E).e ≤ s.m * C.D) : rdOne C E s f e q = some ⟨(far s.m s.p q).1, (far s.m s.p q).2, f, e⟩ := by
  have D0 : (0:ℤ) ≤ C.D := by unfold Con.D; positivity
  have fi : ∀ n : ℕ, fine (C.K E) (s.m + n) (C.iv f e) = true := by
    intro n
    unfold fine
    refine decide_eq_true (.inl ?_)
    rw [Con.KD]; push_cast; nlinarith [mul_nonneg (Int.natCast_nonneg n) D0]
  have u : ups (C.K E) s.m s.p (C.iv s.f s.e) = some (s.m, s.p) := by
    unfold ups; rw [ite_eq_left]; rw [Con.KD]; exact h1
  have f0 := fi 0
  have f1 := fi 1
  rw [Nat.add_zero] at f0
  unfold rdOne rd
  rw [ite_eq_right (by tauto), u]
  simp only [zeros, f0, f1, ite_true]
  unfold far
  by_cases c1 : s.p = pv s.m
  · simp [c1]
  by_cases c2 : 1 = pv (s.m + 1)
  · simp only [c1, ← c2, ite_true, ite_false]
    congr 2; omega
  · have c3 : 1 = pv (s.m + 1 + 1) := by unfold pv at c2 ⊢; split_ifs at c2 ⊢ <;> omega
    simp only [c1, c2, ← c3, ite_true, ite_false]
    congr 2; omega

theorem iv_snd (f e : ℕ) : (C.iv f e).2 = (C.iv f 0).2 + e * C.two.2 := by unfold Con.iv; simp only; push_cast; ring

theorem far_block (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) (t0 : 0 ≤ C.two.2) (t3 : C.three.2 ≤ 2 * C.two.2)
    {q : ℕ} (n : ℕ) {k e : ℕ} {l r : List ℕ} {s : RS} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hf : s.f = 1) (he : s.e + 1 = e)
    (hb : (C.iv 1 (e+3*n)).2 + (C.K E).e ≤ s.m * C.D) (hr : Cl lo hi q e (n + k) r) :
    ∃ r1 r2, r = r1 ++ r2 ∧ Cl lo hi q (e+3*n) k r2 ∧
      RSt C.up lo hi m0 x0 (l ++ r1) ⟨(farN (2*n) s.m s.p q).1, (farN (2*n) s.m s.p q).2, 1, e + 3*n - 1⟩ := by
  have D0 : (0:ℤ) ≤ C.D := by unfold Con.D; positivity
  induction n generalizing e l r s with
  | zero =>
    refine ⟨[], r, rfl, by simpa using hr, ?_⟩
    obtain ⟨m, p, f, e'⟩ := s
    simp only at hf he
    subst hf he
    simpa [farN] using h
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega] at hr
    obtain ⟨a, b, r', rfl, ha, hb', qa, qb, hr⟩ := hr
    have e3 : (C.iv 3 0).2 ≤ (C.iv 1 0).2 + 2 * C.two.2 := by unfold Con.iv; simp; linarith
    have n0 : (0:ℤ) ≤ n * C.two.2 := by positivity
    rw [iv_snd] at hb
    push_cast at hb
    have b1 : (C.iv s.f s.e).2 + (C.K E).e ≤ s.m * C.D := by
      rw [hf, iv_snd]; have : (e:ℤ) = s.e + 1 := by omega
      rw [this] at hb; nlinarith
    have b2 : (C.iv 3 e).2 + (C.K E).e ≤ s.m * C.D := by rw [iv_snd]; nlinarith
    have b3 : (C.iv 1 (e+2)).2 + (C.K E).e ≤ s.m * C.D := by rw [iv_snd]; push_cast; nlinarith
    have g1 := far_gt s.m s.p q
    have up : ∀ {x : ℤ} {m : ℕ}, x ≤ s.m * C.D → s.m < m → x ≤ m * C.D := by
      intro x m h h'
      have : (s.m:ℤ) ≤ m := by omega
      nlinarith
    obtain ⟨h1, _⟩ := rdOne_sound hC hE hP h hm (rdOne_far (q := q) (.inr (.inl rfl)) b1 b2) ha qa
    have r2 := rdOne_far (E := E) (s := ⟨(far s.m s.p q).1, (far s.m s.p q).2, 3, e⟩) (q := q) (f := 1) (e := e+2) (.inl rfl) (up b2 g1) (up b3 g1)
    obtain ⟨h2, g2⟩ := rdOne_sound hC hE hP h1 (by simp only; omega) r2 hb' qb
    simp only at h2 g2
    obtain ⟨r1, r2, rfl, c, h3⟩ := ih (e := e+3) h2 (by simp only; omega) rfl (by simp only)
      (up (by rw [iv_snd]; push_cast; nlinarith) (by simp only; omega)) hr
    refine ⟨a :: b :: r1, r2, rfl, by rw [show e + 3*(n+1) = e+3+3*n by ring]; exact c, ?_⟩
    rw [show e + 3*(n+1) - 1 = e+3+3*n - 1 by omega, show 2*(n+1) = 2*n+1+1 by ring]
    simpa [farN] using h3

end H97509

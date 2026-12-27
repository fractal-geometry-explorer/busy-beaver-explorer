import Arith.Even
import Arith.Log
import Arith.Fast

/-! # The whole computation is right -/

namespace H97509

variable {C : Con} {lo hi : ℕ} {m0 x0 : ℕ}

attribute [local irreducible] cells

theorem rdClimb_sound (hC : C.Ok lo hi) {E1 E2 : ℕ} (hE1 : 3 ≤ E1) (hP1 : E1 ≤ C.P) (hE2 : 3 ≤ E2) (hP2 : E2 ≤ C.P)
    (hT : tableOk C (cells C) E2 = true) (hR : rangeOk C (cells C) (cut0 C) = true) {cv : List (ℤ × ℤ)} (n : ℕ)
    {q k e : ℕ} {l r : List ℕ} {s s' : RS} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E1 + 40 ≤ s.m)
    (hj : rdClimb C cv (cells C) E1 E2 n s e q k = some s') (hr : Cl lo hi q e k r) :
    RSt C.up lo hi m0 x0 (l ++ r) s' ∧ s.m ≤ s'.m := by
  induction n generalizing k e l r s with
  | zero => cases hj
  | succ n ih =>
    unfold rdClimb at hj
    split at hj
    · rename_i hk; subst hk; cases hj; cases hr
      exact ⟨by simpa using h, le_refl _⟩
    rename_i hk
    simp only at hj
    split at hj
    · rename_i s1 h1
      cases hj
      split at h1
      · cases h1
      rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩ <;> exact jump_sound hC hE2 hP2 hT hR h h1 hr
    clear * - hj ih hr h hm hk hC hE1 hP1
    generalize (if k < 12 then 0 else farMax C E1 s e q k) = J at *
    split at hj
    · rename_i s1 h1
      split at h1
      swap
      · cases h1
      rename_i c
      obtain ⟨k', hk'⟩ : ∃ k', k = 6*J + k' := ⟨k - 6*J, by omega⟩
      have hk2 : k - 6*J = k' := by omega
      rw [hk2] at hj
      have hr' : Cl lo hi q e (6*J + k') r := hk' ▸ hr
      clear hr hk' hk2 c hk
      obtain ⟨r1, r2, rfl, hr2, h2, m2⟩ := farJump_sound (J := J) (k := k') hC hE1 hP1 h hm h1 hr'
      obtain ⟨h3, m3⟩ := ih h2 (by omega) hj hr2
      exact ⟨by simpa using h3, by omega⟩
    · split at hj
      · cases hj
      rename_i s1 h1
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨a, b, r', rfl, ha, hb, qa, qb, hr⟩ := hr
      obtain ⟨h2, m2⟩ := rdPair_sound hC hE1 hP1 h hm h1 ha hb qa qb
      obtain ⟨h3, m3⟩ := ih h2 (by omega) hj hr
      exact ⟨by simpa using h3, by omega⟩

/-- the counter meets a fatal block after some blocks of `r` -/
def Meets (u : Bool) (m0 x0 : ℕ) (r : List ℕ) : Prop :=
  ∃ r1 b r2 M, r = r1 ++ b :: r2 ∧ Go u m0 x0 (r1 ++ [b]) (M+1) (v (M+1) + 1) [b] ∧ 2 * v (M+4) ≤ b

theorem isFatal_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {l r : List ℕ} {s : RS} {f e b : ℕ}
    (hf' : f = 1 ∨ f = 3 ∨ f = 7)
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hj : isFatal C E s f e = true) (hb : Bl lo hi f e b) :
    Meets C.up m0 x0 (l ++ b :: r) := by
  obtain ⟨a, c, g, h1, h3, hp, ha, hf⟩ := h
  unfold isFatal at hj
  split at hj
  · cases hj
  rename_i m p h0
  obtain ⟨c1, c2⟩ := of_decide_eq_true hj
  have hK := hC.K hE hP
  obtain ⟨x, g', r1, r2, r3, r4⟩ := ups_sound hK (iv_In hC E hf ha) hm h1 (by omega) hp h0 [b]
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
  have g2 := Go.climb (u := C.up) [b] r1 r2
  rw [ite_eq_right (by rw [r3, ← pv_eq]; exact c1)] at g2
  have big := above2 hK (iv_In hC E hf' hb) (l := M+2+3) (by show 2*E + 40 ≤ _; omega) (by rw [Con.KD]; push_cast at c2 ⊢; exact c2)
  exact ⟨l, b, r, M+1, rfl, ((g.app [b]).trans g').trans g2, by show 2 * v (M+2+3) ≤ b; omega⟩

theorem rdSegs_sound (hC : C.Ok lo hi) {E1 E2 : ℕ} (hE1 : 3 ≤ E1) (hP1 : E1 ≤ C.P) (hE2 : 3 ≤ E2) (hP2 : E2 ≤ C.P)
    (hT : tableOk C (cells C) E2 = true) (hR : rangeOk C (cells C) (cut0 C) = true) {cv : List (ℤ × ℤ)} (n : ℕ)
    (ss : List Seg) {l r : List ℕ} {s : RS} {o : ℕ} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E1 + 40 ≤ s.m)
    (hj : rdSegs C cv (cells C) E1 E2 n s ss = some o) (hr : Qs lo hi ss r) : Meets C.up m0 x0 (l ++ r) := by
  induction ss generalizing l r s with
  | nil => simp [rdSegs] at hj
  | cons g ss ih =>
    cases g with
    | one f e q =>
      obtain ⟨b, r', rfl, hb, hq, hr⟩ := hr
      unfold rdSegs at hj
      split at hj
      · rename_i hF
        exact isFatal_sound hC hE1 hP1 hF.2 h hm hF.1 hb
      · split at hj
        · cases hj
        rename_i s1 h1
        obtain ⟨h2, m2⟩ := rdOne_sound hC hE1 hP1 h hm h1 hb hq
        simpa using ih h2 (by omega) hj hr
    | climb e k q =>
      obtain ⟨r1, r2, rfl, h1, hr⟩ := hr
      unfold rdSegs at hj
      split at hj
      · cases hj
      rename_i s1 h2
      obtain ⟨h3, m3⟩ := rdClimb_sound hC hE1 hP1 hE2 hP2 hT hR n h hm h2 h1
      simpa using ih h3 (by omega) hj hr

theorem rdExact_sound (n : ℕ) {m x m' x' : ℕ} {l : List ℕ} (h : rdExact n m x l = some (m', x')) :
    Go true m x l m' x' [] ∧ x' ≤ v m' := by
  induction n generalizing m x l with
  | zero => cases h
  | succ n ih =>
    unfold rdExact at h
    simp only [vf_eq] at h
    split at h
    · rename_i c
      obtain ⟨g, b⟩ := ih h
      exact ⟨(Go.up l c).trans g, b⟩
    rename_i c1
    split at h
    · rename_i c2
      split at h
      swap
      · cases h
      rename_i c3
      split at h
      · cases h; exact ⟨.refl _ _ _ _, c2.le⟩
      · obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        obtain ⟨g, b⟩ := ih h
        exact ⟨(Go.turns l _ c3.1 (by omega)).trans g, b⟩
    rename_i c2
    cases l with
    | nil =>
      simp only at h
      split at h
      · rename_i c3; cases h; exact ⟨.refl _ _ _ _, c3.le⟩
      · cases h
    | cons a l' => cases m with
      | zero => cases h
      | succ m =>
        simp only at h
        split at h
        · rename_i c3
          obtain ⟨g, b⟩ := ih h
          exact ⟨by rw [c3]; exact (Go.eat m a l').trans g, b⟩
        · rename_i c3
          split at h
          · cases h
          rename_i c4
          obtain ⟨g, b⟩ := ih h
          refine ⟨?_, b⟩
          rw [show x = v (m+1) + 1 by omega]
          exact (Go.zero m a l' c4 (by simp)).trans g

theorem prun_sound (H : PstepSound) (n k : ℕ) {t t' : PS} {s : Nums} (h : prun n k t = some t') (hs : Match t s) :
    ∃ s', Rounds s s' ∧ Match t' s' := by
  induction k generalizing t s with
  | zero => cases h
  | succ k ih =>
    unfold prun at h
    split at h
    · cases h; exact ⟨s, .refl _, hs⟩
    split at h
    · cases h
    rename_i t1 h1
    obtain ⟨s1, r1, m1⟩ := H _ _ _ h1 hs
    obtain ⟨s2, r2, m2⟩ := ih h m1
    exact ⟨s2, r1.trans r2, m2⟩

/-- **If the computation says yes, the counter meets a fatal block.** -/
theorem check_sound (H : PstepSound) {P E1 E2 k0 left : ℕ} {s : Nums} (g : Good s) (h : check P E1 E2 k0 left s = true) :
    ∃ t, Rounds s t ∧ Fatal t := by
  unfold check at h
  split at h
  · cases h
  rename_i x h0
  obtain ⟨R0, _⟩ := iter_rounds k0 g (by simpa [XS.of_nums] using xiter_eq k0 (XS.of_ok s) h0)
  generalize x.nums = s0 at *
  simp only at h
  split at h
  · cases h
  rename_i t ht
  split at h
  · cases h
  rename_i C hCon
  split at h
  swap
  · cases h
  rename_i hh
  rw [show s0.m = PS.m ⟨s0.m, s0.j, s0.r, [], 0, s0.r.sum, s0.r.sum, s0.r.sum % 2⟩ from rfl, prunU_eq] at ht
  obtain ⟨tied, p1, p2, e1, e2, e3, e4, hT, hR⟩ := hh
  obtain ⟨hC, hCP, hu⟩ := mkCon_ok p1 p2 hCon
  obtain ⟨s1, R1, M⟩ := prun_sound H _ _ ht (s := s0)
    ⟨rfl, rfl, tied, ⟨by simp, by simp⟩, rfl, [], by simp, by simp [Qs]⟩
  split at h
  swap
  · cases h
  rename_i m x f e q ss hx hss
  rw [rdExactU_eq] at hx
  split at h
  swap
  · cases h
  rename_i hh
  obtain ⟨x1, hm, hf⟩ := hh
  split at h
  · cases h
  rename_i m' p hz
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨D, eD, hD⟩ := M.queue
  rw [hss] at hD
  obtain ⟨b, D', rfl, hb, hq, hD'⟩ := hD
  obtain ⟨g1, x2⟩ := rdExact_sound _ hx
  subst hCP
  obtain ⟨c', g2, c1, c3, cp, cm, _⟩ := zeros_sound (hC.K e1 e2) (iv_In hC E1 hf hb) 3 m (x%2) q x 0 hm x1 x2 rfl
    (by simpa using hq) (by omega) hz []
  rw [← hu] at g1
  have st : RSt C.up t.lo t.hi t.m t.j (t.L ++ [b]) ⟨m', p, f, e⟩ :=
    ⟨b, c', (g1.app [b]).trans (by change Go C.up _ _ _ _ _ _ at g2; simpa using g2), c1, c3, cp, hb, hf⟩
  obtain ⟨r1, b', r2, M', er, g3, big⟩ := rdSegs_sound hC e1 e2 e3 e4 hT hR _ ss st (by simp only; omega) ho hD'
  have er' : r1 ++ [b'] ++ r2 = s1.r := by rw [eD]; simpa using er.symm
  obtain ⟨u, R2, F⟩ := g3.fatal (l' := []) big r2 s1.N
  refine ⟨u, R0.trans (R1.trans ?_), F⟩
  have : s1 = ⟨t.m, t.j, r1 ++ [b'] ++ r2, s1.N⟩ := by rw [er', ← M.m, ← M.j]
  rw [this]; exact R2

end H97509

import Cascade
set_option linter.unusedSimpArgs false

namespace H65140
open TM

/-! ## The fuel bound for a pending gap `3q+1`

The word's number plus twice the counter's value is kept by the regular steps.  A pending gap `3q+1` drifts up by a
bit at each collision on it, and the quantity stays the same if the gap is counted as a bit (as if it were `3q+2`).
`vh` is that value: every gap `g` moves the next bit up by `(g + 2) / 3`. -/

def vh : Nat → List Nat → Nat
  | a, [] => 2 ^ (a - 1)
  | a, g :: G => 2 ^ (a - 1) + vh (a + (g + 2) / 3) G

/-- The fuel bound: with a pending gap `3q+1` first, word plus twice that value is below `2 ^ (B+1) + 2 ^ B + 1`. -/
def F1c (c : AC) : Prop :=
  mres c.G = some 1 → wn c.W + 2 * vh c.a c.G ≤ 2 ^ (bw c.W + 1) + 2 ^ bw c.W + 1

/-- The other exception: a collision at the word's end (`[3, x]`) on a gap of 1 with too much counter above it. -/
def Xc3 (c : AC) : Prop :=
  ∃ x t X, c.W = [3, x] ∧ c.a = 1 ∧ lead2 c.G = (t, 1 :: X) ∧
    2 ^ (bw c.W + 1) + 2 ^ (knext c.a c.G + 2) < 2 * (wn c.W + 2 * vh c.a c.G)

/-- All exceptions. -/
def Xe (c : AC) : Prop := Xc c ∨ Xc3 c

/-- The invariant with the fuel bound. -/
def J3 (c : AC) : Prop := J2 c ∧ F1c c

theorem vh_rep2 : ∀ (t a : Nat) (X : List Nat), 1 ≤ a →
    vh a (List.replicate t 2 ++ X) + 2 ^ (a - 1) = 2 ^ (a - 1 + t) + vh (a + t) X
  | 0, a, X, _ => by simp; omega
  | t + 1, a, X, ha => by
    rw [List.replicate_succ, List.cons_append]
    simp only [vh, show (2 + 2) / 3 = 1 by decide]
    have ih := vh_rep2 t (a + 1) X (by omega)
    have e1 : a + 1 - 1 + t = a - 1 + (t + 1) := by omega
    have e2 : a + 1 + t = a + (t + 1) := by omega
    rw [e1, e2] at ih
    have := two_pow_pred ha
    have e3 : a + 1 - 1 = a := by omega
    rw [e3] at ih
    omega

theorem vh_aligned : ∀ (G : List Nat) (a : Nat), mres G = none → vh a G = lowv a G
  | [], a, _ => rfl
  | g :: G, a, h => by
    simp only [mres] at h
    split at h
    · rename_i hg
      simp only [vh, lowv, hg, if_true, show (g + 2) / 3 = (g + 1) / 3 by omega, vh_aligned G _ h]
    · cases h

/-- The value is below the top bit that the counter's length and its misaligned gaps allow. -/
theorem vh_lt : ∀ (G : List Nat) (a : Nat), 1 ≤ a → vh a G + 2 ^ (a - 1) ≤ 2 ^ (a + psum G + nmis G)
  | [], a, ha => by simp [vh, psum, nmis]; have := two_pow_pred ha; omega
  | g :: G, a, ha => by
    have ih := vh_lt G (a + (g + 2) / 3) (by omega)
    simp only [vh, psum, nmis]
    have hd : (g + 2) / 3 ≤ (g + 1) / 3 + (if g % 3 = 2 then 0 else 1) := by split <;> omega
    have h1 := pow_le (show a + (g + 2) / 3 + psum G + nmis G ≤ a + ((g + 1) / 3 + psum G) + ((if g % 3 = 2 then 0 else 1) + nmis G) by omega)
    have h2 := two_pow_pred ha
    rcases Nat.eq_zero_or_pos ((g + 2) / 3) with h0 | h0
    · -- the gap 0: two bits at one place, and the gap counts as misaligned
      have hg : g % 3 ≠ 2 := by omega
      simp only [hg, if_false] at hd h1 ⊢
      simp only [h0, Nat.add_zero] at ih h1 ⊢
      have h3 := pow_le (show a ≤ a + psum G + nmis G by omega)
      have h4 : 2 ^ (a + ((g + 1) / 3 + psum G) + (1 + nmis G)) = 2 * 2 ^ (a + psum G + nmis G) := by
        rw [show a + ((g + 1) / 3 + psum G) + (1 + nmis G) = a + psum G + nmis G + 1 by omega, pow_succ2]
      omega
    · have h3 := pow_le (show a ≤ a + (g + 2) / 3 - 1 by omega)
      omega

/-! ## The regular steps keep the bound -/

theorem F1c_reg {W W' : List Nat} {a a' : Nat} {G G' : List Nat} (hF : F1c ⟨W, a, G⟩)
    (hw : wn W' + 2 = wn W) (hB : bw W' = bw W) (hv : vh a' G' = vh a G + 1) (hm : mres G' = mres G) :
    F1c ⟨W', a', G'⟩ := by
  intro h1
  simp only at h1 hF ⊢
  rw [hm] at h1
  have := hF h1
  simp only at this
  rw [hB, hv]; omega

theorem wide_vh {a : Nat} (G : List Nat) (ha : 2 ≤ a) : vh 1 ((3 * (a - 2) + 2) :: G) = vh a G + 1 := by
  simp only [vh, show 1 + (3 * (a - 2) + 2 + 2) / 3 = a by omega]; simp; omega

theorem Jg_K {m1 m2 : Option Nat} {w B v K e1 e2 : Nat} (h : Jg m1 m2 w B v K e1 e2) (hm : m1 ≠ none) :
    K ≤ B + 1 := by
  match m1, m2, h with
  | none, _, _ => exact absurd rfl hm
  | some 0, none, h => simp only [Jg] at h; omega
  | some (_ + 1), none, h => simp only [Jg] at h; omega
  | some 0, some _, h => simp only [Jg] at h; omega
  | some (_ + 1), some _, h => simp only [Jg] at h; omega

/-- A counter shorter than the word, counting its misaligned gaps, satisfies the bound. -/
theorem F1c_short {W : List Nat} {a : Nat} {G : List Nat} (hW : goodW W) (ha : 1 ≤ a)
    (hK : a + psum G + nmis G ≤ bw W) : F1c ⟨W, a, G⟩ := by
  intro _
  simp only
  have h1 := wn_lt hW
  have h2 := vh_lt G a ha
  have h3 := pow_le hK
  have h4 := pow_succ2 (bw W)
  have := Nat.one_le_two_pow (n := a - 1)
  omega

theorem coll_Eb2 {s p g U : Nat} {C : List Nat} {a' d : Nat} (h : coll s p g U = some (C, a', d)) : 2 ≤ Eb C := by
  unfold coll at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [Eb] <;> omega

theorem unit_vh0 (t : Nat) : vh (t + 2) [] = vh 1 (List.replicate t 2) + 1 := by
  have := vh_rep2 t 1 [] (Nat.le_refl 1)
  simp only [List.append_nil, vh] at this
  simp only [vh]
  rw [show t + 2 - 1 = t + 1 by omega, pow_succ2]
  rw [show 1 + t - 1 = t by omega] at this
  simp at this; omega

theorem unit_vh {hh : Nat} (t : Nat) (G0 : List Nat) (h3 : 3 ≤ hh) :
    vh (t + 2) ((hh - 3) :: G0) = vh 1 (List.replicate t 2 ++ hh :: G0) + 1 := by
  have := vh_rep2 t 1 (hh :: G0) (Nat.le_refl 1)
  simp only [vh] at this ⊢
  rw [show t + 2 + (hh - 3 + 2) / 3 = 1 + t + (hh + 2) / 3 by omega, show t + 2 - 1 = t + 1 by omega, pow_succ2]
  rw [show 1 + t - 1 = t by omega] at this
  simp at this; omega

/-- **The bound is kept by `astep`.** -/
theorem F1c_astep (c c' : AC) (hJ : J2 c) (hF : F1c c) (hX : ¬ Xc c) (h : astep c = some c') : F1c c' := by
  obtain ⟨_, ha', hG'⟩ := astep_inv c c' (J2_inv hJ) (J2_notlost hJ hX) h
  obtain ⟨W, a, G⟩ := c
  have hJ0 := hJ
  obtain ⟨hW, ha, hG, hn, -⟩ := hJ
  simp only at hW ha hG hn
  unfold astep at h
  split at h
  · -- the anomaly `[x]`: the new gap is `3q`
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hc : x % 2 = 0 ∧ 2 ≤ x ∧ 1 ≤ a
    · rw [ite_t hc] at h; cases h
      intro h1; simp only [mres, show (3 * (a - 1)) % 3 ≠ 2 by omega, if_false] at h1
      simp only [Option.some.injEq] at h1; omega
    · rw [ite_f hc] at h; cases h
  · -- the anomaly `[1, x]`: the new gap `3q+1` is counted as a bit below the old counter
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hx : x % 2 = 0 ∧ 2 ≤ x
    · rw [ite_t hx] at h
      by_cases h2 : 2 ≤ a
      · rw [ite_t h2] at h; cases h
        intro _
        dsimp only
        obtain ⟨f1, f2, f3⟩ := fresh_facts ((x - 2) / 2)
        have w3 : wn (3 :: fresh x) + 2 = 4 * 2 ^ ((x - 2) / 2) := by
          rw [wn_three _ f3]; have : wn (fresh x) + 1 = 2 ^ ((x - 2) / 2) := f1; omega
        have b3 : bw (3 :: fresh x) = (x - 2) / 2 + 2 := by
          rw [bw_three _ f3]; have : bw (fresh x) = (x - 2) / 2 := f2; omega
        have w0 : wn [1, x] = 1 := by simp [wn]
        have b0 : bw [1, x] = (x - 2) / 2 + 1 := by simp [bw]; omega
        have hv : vh 1 ((3 * (a - 2) + 1) :: G) = 1 + vh a G := by
          simp only [vh, show 1 + (3 * (a - 2) + 1 + 2) / 3 = a by omega]
        rw [hv, b3]
        have q1 : 2 ^ ((x - 2) / 2 + 1) = 2 * 2 ^ ((x - 2) / 2) := pow_succ2 _
        have q2 : 2 ^ ((x - 2) / 2 + 1 + 1) = 4 * 2 ^ ((x - 2) / 2) := by rw [pow_succ2, q1]; omega
        have q3 : 2 ^ ((x - 2) / 2 + 2) = 4 * 2 ^ ((x - 2) / 2) := pow_succ4 _
        have q4 : 2 ^ ((x - 2) / 2 + 2 + 1) = 8 * 2 ^ ((x - 2) / 2) := by rw [pow_succ2, q3]; omega
        -- the old value is bounded
        have hb : 2 * vh a G ≤ 6 * 2 ^ ((x - 2) / 2) := by
          cases e1 : mres G with
          | none =>
            rw [e1] at hn; simp only [Jg] at hn; rw [w0, b0] at hn
            rw [vh_aligned G a e1]; omega
          | some r =>
            rcases mres_some e1 with rfl | rfl
            · exfalso; apply hX; left
              have two : ∀ r2, mres2 G = some r2 → False := by
                intro r2 e2
                rw [e1, e2] at hn
                have := fuel_two (W := [1, x]) ha e1 e2 hn; rw [w0] at this; omega
              cases e2 : mres2 G with
              | some r2 => exact (two _ e2).elim
              | none =>
                have := nmis_one e1 e2
                have := nz_pos e1; have := nz_le G
                exact ⟨Or.inl rfl, (by simp only; omega), (by simp only; omega)⟩
            · have := hF e1; simp only at this; rw [w0, b0] at this; omega
        omega
      · rw [ite_f h2] at h; cases h
    · rw [ite_f hx] at h; cases h
  · rename_i hne1 hne2
    by_cases hw : wshape W = true
    · rw [ite_t hw] at h
      have hWg := goodW_of_wshape hW hw
      have hw2 := wn_ge2_of_wshape hWg hw
      obtain ⟨p1, p2, p3⟩ := wn_phi2 hWg hw2
      by_cases h2 : 2 ≤ a
      · -- the wide step
        rw [ite_t h2] at h; cases h
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := wide_facts G h2
        exact F1c_reg hF p1 p2 (wide_vh G h2) q4
      · rw [ite_f h2] at h
        by_cases h1 : a = 1
        · rw [ite_t h1] at h
          subst h1
          have hsp := lead2_spec G
          split at h
          · -- the unit step that ends the gaps
            rename_i t e
            cases h
            rw [e] at hsp; simp only [List.append_nil] at hsp
            have hm : mres G = none := by rw [hsp, ← List.append_nil (List.replicate t 2), mres_rep2]; rfl
            refine F1c_reg hF p1 p2 ?_ (by rw [hm]; rfl)
            rw [hsp]; exact unit_vh0 t
          · rename_i t hh G0 e
            have hsp' : G = List.replicate t 2 ++ hh :: G0 := by rw [e] at hsp; exact hsp
            by_cases h3 : 3 ≤ hh
            · -- the unit step
              rw [ite_t h3] at h; cases h
              obtain ⟨s1, s2, s3, s4⟩ := lowv_sub3 (G := G0) (t + 1) (by omega) h3
              subst hsp'
              exact F1c_reg hF p1 p2 (unit_vh t G0 h3) (by rw [s4, mres_rep2])
            · rw [ite_f h3] at h
              by_cases hh1 : hh ≤ 1
              · rw [ite_t hh1] at h
                subst hsp'
                -- a collision: the word grows by at least two bits, the counter does not
                have hKB : 1 + psum (List.replicate t 2 ++ hh :: G0) ≤ bw W + 1 :=
                  Jg_K hn (by rw [mres_rep2]; simp [mres, show hh % 3 ≠ 2 by omega])
                rw [psum_rep2] at hKB
                have hpsum0 : psum (hh :: G0) = psum G0 := by simp only [psum]; omega
                rw [hpsum0] at hKB
                have hsp0 := lead2_spec G0
                split at h
                · rename_i C a2 d hc e3
                  cases h
                  obtain ⟨b1, b2, b3, b4⟩ := bump_facts p3
                  have hgW := goodW_append (coll_spec hc).2 b4
                  obtain ⟨-, -, w3, -⟩ := wn_app C b3
                  have := coll_Eb2 hc
                  have ha2 := (coll_rows1 hc).2.1
                  subst ha2
                  refine F1c_short hgW (Nat.le_refl 1) ?_
                  rw [w3, b2, p2]; simp [psum, nmis]; omega
                · rename_i C a2 d h' G1 hc e3
                  by_cases h5 : 5 ≤ h'
                  · rw [ite_t h5] at h; cases h
                    obtain ⟨b1, b2, b3, b4⟩ := bump_facts p3
                    have hgW := goodW_append (coll_spec hc).2 b4
                    obtain ⟨-, -, w3, -⟩ := wn_app C b3
                    have := coll_Eb2 hc
                    have hrow := coll_rows1 hc
                    have ha2 := hrow.2.1
                    subst ha2
                    refine F1c_short hgW (Nat.le_refl 1) ?_
                    rw [e3] at hsp0
                    have hps : psum G0 = (lead2 G0).1 + ((h' + 1) / 3 + psum G1) := by
                      conv => lhs; rw [hsp0]
                      rw [psum_rep2]; rfl
                    have hn' : nmis ((h' - 5 + d) :: G1) ≤ 2 := hG'
                    rw [w3, b2, p2]; simp only [psum]; omega
                  · rw [ite_f h5] at h; cases h
                · cases h
              · rw [ite_f hh1] at h; cases h
        · rw [ite_f h1] at h; cases h
    · rw [ite_f hw] at h; cases h

/-! ## The anomaly inside the word -/

theorem J3_inner {x y a : Nat} {V G : List Nat} (hJ : J2 ⟨x :: y :: V, a, G⟩) (hx : x % 2 = 0 ∧ 2 ≤ x)
    (ha : 1 ≤ a) : J3 ⟨List.replicate ((x - 2) / 2) 1 ++ (y + 2) :: V, 1, (3 * (a - 1)) :: G⟩ := by
  obtain ⟨hW, -, hG, hn, hE⟩ := hJ
  simp only at hW hG hn hE
  have hev : ev (x :: y :: V) = true := by simp [ev, hx.1]
  obtain ⟨h0, hKB, -⟩ := hE hev
  have hW2 : goodW (y :: V) := hW.2
  obtain ⟨i1, i2⟩ := inner_facts hx hW2
  have hgW : goodW (List.replicate ((x - 2) / 2) 1 ++ (y + 2) :: V) := goodW_append (ones_odd _) (goodW_add2 hW2)
  have hwl := wn_lt hgW
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := an1_gap G ha
  have hm : mres G = none := (mres_none G).2 h0
  refine ⟨⟨goodH_of_goodW hgW, Nat.le_refl 1, ?_, ?_, fun he => by rw [ev_goodW hgW] at he; cases he⟩, ?_⟩
  · simp only [nmis, show (3 * (a - 1)) % 3 ≠ 2 by omega, if_false]; omega
  · simp only
    rw [g1, g3, g4, hm, g6, i2]; rw [i2] at hwl
    simp only [Jg]
    have := pow_succ2 (bw (x :: y :: V))
    omega
  · intro h1; simp only at h1; rw [g3] at h1; cases h1

end H65140

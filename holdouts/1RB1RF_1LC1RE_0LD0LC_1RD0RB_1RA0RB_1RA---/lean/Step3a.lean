import RowsBase
set_option linter.unusedSimpArgs false

/-! # Counter and word facts for the steps of `xstep` under the fuel invariant `J3` -/

namespace H65140
open TM

/-- The fuel counter is at least the top bit of the counter. -/
theorem vh_K : ∀ (G : List Nat) (a : Nat), 1 ≤ a → 2 ^ (a - 1 + psum G) ≤ vh a G
  | [], a, _ => by simp [vh, psum]
  | g :: G, a, ha => by
    have ih := vh_K G (a + (g + 2) / 3) (by omega)
    have := pow_le (show a - 1 + psum (g :: G) ≤ a + (g + 2) / 3 - 1 + psum G by simp only [psum]; omega)
    have := Nat.one_le_two_pow (n := a - 1)
    simp only [vh]; omega

/-- With a first misaligned gap of residue 1, the fuel counter has one bit more. -/
theorem vh_K1 : ∀ (G : List Nat) (a : Nat), 1 ≤ a → mres G = some 1 → 2 ^ (a + psum G) ≤ vh a G
  | [], _, _, h => by simp [mres] at h
  | g :: G, a, ha, h => by
    simp only [mres] at h
    simp only [vh, psum]
    have := Nat.one_le_two_pow (n := a - 1)
    by_cases hg : g % 3 = 2
    · rw [if_pos hg] at h
      have ih := vh_K1 G (a + (g + 2) / 3) (by omega) h
      have := pow_le (show a + ((g + 1) / 3 + psum G) ≤ a + (g + 2) / 3 + psum G by omega)
      omega
    · rw [if_neg hg] at h
      simp only [Option.some.injEq] at h
      have ih := vh_K G (a + (g + 2) / 3) (by omega)
      have := pow_le (show a + ((g + 1) / 3 + psum G) ≤ a + (g + 2) / 3 - 1 + psum G by omega)
      omega

/-- The counter facts of a collision on a gap 1 after `t` gaps of 2. -/
theorem one_facts (t : Nat) (G0 : List Nat) :
    lowv 1 (List.replicate t 2 ++ 1 :: G0) + 1 = 2 ^ (t + 1) ∧ knext 1 (List.replicate t 2 ++ 1 :: G0) = t + 1 ∧
    mres (List.replicate t 2 ++ 1 :: G0) = some 1 ∧ mres2 (List.replicate t 2 ++ 1 :: G0) = mres G0 ∧
    knext2 1 (List.replicate t 2 ++ 1 :: G0) = t + 1 + kn0 G0 ∧
    psum (List.replicate t 2 ++ 1 :: G0) = t + psum G0 ∧
    vh 1 (List.replicate t 2 ++ 1 :: G0) + 1 = 2 ^ (t + 1) + vh (t + 2) G0 := by
  have r1 := lowv_rep2 t 1 (1 :: G0) (Nat.le_refl 1)
  rw [lowv_mis _ _ (by decide)] at r1
  simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add] at r1
  have v1 := vh_rep2 t 1 (1 :: G0) (Nat.le_refl 1)
  simp only [vh, Nat.sub_self, Nat.pow_zero, Nat.zero_add, show (1 + 2) / 3 = 1 from rfl] at v1
  rw [knext_rep2, knext_mis _ _ (by decide), mres_rep2, mres_mis _ (by decide), mres_rep2', mres2_mis _ (by decide),
    knext2_rep2, knext2_mis _ _ (by decide), psum_rep2, knext_eq]
  have := pow_succ2 t
  rw [show 1 + t - 1 = t by omega] at r1 v1
  refine ⟨by omega, by omega, rfl, rfl, by simp; omega, by simp [psum], ?_⟩
  rw [show 1 + t + 1 = t + 2 by omega] at v1
  omega

/-! ## Words -/

theorem wn_rep1 : ∀ (n : Nat) (Y : List Nat), Y ≠ [] → wn (List.replicate n 1 ++ Y) + 1 = 2 ^ n * (wn Y + 1)
  | 0, Y, _ => by simp
  | n + 1, Y, hY => by
    have ih := wn_rep1 n Y hY
    rw [List.replicate_succ, List.cons_append]
    have hne : List.replicate n 1 ++ Y ≠ [] := by simp [hY]
    obtain ⟨z, Z, hz⟩ := List.exists_cons_of_ne_nil hne
    rw [hz, wn_cons]; rw [hz] at ih
    simp only [show (1 + 1) / 2 = 1 from rfl, show (1 - 1) / 2 = 0 from rfl, Nat.pow_zero, Nat.pow_one, Nat.pow_succ]
    have := Nat.mul_assoc 2 (2 ^ n) (wn Y + 1)
    rw [Nat.mul_comm (2 ^ n) 2]
    omega

theorem bw_rep1 : ∀ (n : Nat) (Y : List Nat), Y ≠ [] → bw (List.replicate n 1 ++ Y) = n + bw Y
  | 0, Y, _ => by simp
  | n + 1, Y, hY => by
    have ih := bw_rep1 n Y hY
    rw [List.replicate_succ, List.cons_append]
    have hne : List.replicate n 1 ++ Y ≠ [] := by simp [hY]
    obtain ⟨z, Z, hz⟩ := List.exists_cons_of_ne_nil hne
    rw [hz, bw_cons]; rw [hz] at ih
    omega

/-- `addj` with an even `j` doubles the word's number `j / 2` times. -/
theorem addj_facts {j : Nat} {V : List Nat} (hj : j % 2 = 0) (hV : goodW V) :
    wn (addj j V) = 2 ^ (j / 2) * wn V ∧ bw (addj j V) = bw V + j / 2 ∧ addj j V ≠ [] := by
  match V, hV with
  | [x], hV =>
    obtain ⟨h1, h2⟩ := hV
    simp only [addj, wn, bw, Nat.mul_zero]
    refine ⟨trivial, by omega, by simp⟩
  | b :: y :: V, hV =>
    have hb : b % 2 = 1 := hV.1
    simp only [addj, wn_cons, bw_cons]
    have e1 : (b + j + 1) / 2 = (b + 1) / 2 + j / 2 := by omega
    have e2 : (b + j - 1) / 2 = (b - 1) / 2 + j / 2 := by omega
    rw [e1, e2, Nat.pow_add, Nat.pow_add]
    refine ⟨?_, by omega, by simp⟩
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (j / 2)) (2 ^ ((b + 1) / 2)), Nat.mul_assoc,
      Nat.mul_comm (2 ^ (j / 2)) (2 ^ ((b - 1) / 2))]

/-! ## The pre-collision state on a gap 1 -/

/-- What `J3` says before a collision on a gap 1 after `t` gaps of 2. -/
theorem pre1 {W : List Nat} {t : Nat} {G0 : List Nat} (hJ : J3 ⟨W, 1, List.replicate t 2 ++ 1 :: G0⟩) :
    wn W + 2 * (2 ^ (t + 1) - 1) ≤ 2 ^ (bw W + 1) + 1 ∧ 1 + t + psum G0 ≤ bw W ∧
    wn W + 2 * (2 ^ (t + 1) + vh (t + 2) G0 - 1) ≤ 2 ^ (bw W + 1) + 2 ^ bw W + 1 ∧
    (mres G0 = none ∨ (mres G0 = some 1 ∧ 2 ^ (t + 1 + kn0 G0 + 2) + 1 ≤ wn W + 2 * (2 ^ (t + 1) - 1) + 2 ^ (t + 2))) ∧
    nmis G0 ≤ 1 ∧ goodH W := by
  obtain ⟨⟨hW, -, hn, hG, -⟩, hF⟩ := hJ
  simp only at hW hn hG hF
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := one_facts t G0
  rw [f3, f4, f2, f5, f6] at hG
  have hl : lowv 1 (List.replicate t 2 ++ 1 :: G0) = 2 ^ (t + 1) - 1 := by omega
  rw [hl] at hG
  have hF' := hF f3
  have hv : vh 1 (List.replicate t 2 ++ 1 :: G0) = 2 ^ (t + 1) + vh (t + 2) G0 - 1 := by omega
  rw [hv] at hF'
  have hn0 : nmis G0 ≤ 1 := by
    simp [nmis_append, nmis_rep, nmis] at hn; omega
  refine ⟨?_, ?_, hF', ?_, hn0, hW⟩
  · cases e : mres G0 <;> rw [e] at hG <;> simp only [Jg] at hG <;> omega
  · cases e : mres G0 <;> rw [e] at hG <;> simp only [Jg] at hG <;> omega
  · cases e : mres G0 with
    | none => left; rfl
    | some r =>
      right; rw [e] at hG; simp only [Jg] at hG
      obtain ⟨rfl, -, -, h4⟩ := hG
      exact ⟨rfl, by rw [show t + 1 + 1 = t + 2 by omega] at h4; omega⟩

/-- **Views A, C and D**: the word loses 4 and keeps its bits; the first gap after is misaligned with a unit counter. -/
theorem J3_ACD {W W' : List Nat} {t : Nat} {G0 G' : List Nat}
    (hJ : J3 ⟨W, 1, List.replicate t 2 ++ 1 :: G0⟩) (hW' : goodH W') (hev : ev W' = false)
    (hw : wn W' + 4 = wn W) (hB : bw W' = bw W)
    (r1 : nmis G' ≤ 2) (r2 : vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2)
    (r3 : mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3)
    (r4 : mc (mres G') ≠ 2) (r5 : lowv 1 G' = 1)
    (r6 : mc (mres G') ≠ 1 ∨ t + 1 ≤ kn0 G') (r7 : mc (mres G') = 1 ∨ mc (mres2 G') = 2)
    (r8 : mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) :
    J3 ⟨W', 1, G'⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre1 hJ
  have hBW := wn_ltH p6
  obtain ⟨-, -, -, -, -, -, f7⟩ := one_facts t G0
  have hB1 := wn_ltH hW'
  rw [hB] at hB1
  have hK := vh_K G' 1 (Nat.le_refl 1)
  simp only [Nat.sub_self, Nat.zero_add] at hK
  have hb := pow_succ2 (bw W)
  have hb2 := pow_succ2 (bw W + 1)
  have hpos := Nat.one_le_two_pow (n := t + 1)
  have hpos2 := Nat.one_le_two_pow (n := bw W)
  -- the post counter has at most `bw W` bits above its unit
  have hp : psum G' + 1 ≤ bw W := by
    rcases Nat.lt_or_ge (psum G') (bw W) with h | h
    · omega
    · exfalso
      have := pow_le h
      cases e : mres G' with
      | none => rw [e] at r4; simp at r4
      | some r =>
        have hr := mres_lt e
        rw [e] at r3; simp only [mc_some] at r3
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · omega
        · have := vh_K1 G' 1 (Nat.le_refl 1) e
          rw [show 1 + psum G' = psum G' + 1 from by omega, pow_succ2] at this
          omega
  refine ⟨⟨hW', Nat.le_refl 1, r1, ?_, fun h => by rw [hev] at h; cases h⟩, ?_⟩
  · simp only
    rw [knext_eq, knext2_eq, r5, hB]
    cases e : mres G' with
    | none => rw [e] at r4; simp at r4
    | some r =>
      have hr := mres_lt e
      rw [e] at r7 r6; simp only [mc_some] at r7 r6
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have e2 : mres2 G' = none := by
          cases e2 : mres2 G' with
          | none => rfl
          | some r2 => rw [e2] at r7; have := mres2_lt e2; simp at r7; omega
        rw [e2]; simp only [Jg]; omega
      · cases e2 : mres2 G' with
        | none => simp only [Jg]; omega
        | some r2 =>
          rw [e2] at r8; simp only [mc_some] at r8
          have := mres2_lt e2
          rcases r8 with r8 | ⟨r8a, r8b⟩
          · omega
          · rcases p4 with p4 | ⟨p4a, p4b⟩
            · rw [p4] at r8a; simp at r8a; omega
            · rw [p4a] at r8a; simp only [mc_some] at r8a
              subst r8a
              simp only [Jg]
              have q1 := pow_le (show 1 + kn20 G' + 2 ≤ t + 1 + kn0 G0 + 2 by omega)
              have q2 := pow_le (show t + 3 ≤ 1 + kn0 G' + 1 by omega)
              have q3 := pow_succ2 (t + 2)
              have q4 := pow_succ2 (t + 1)
              refine ⟨by simp, by omega, by omega, ?_⟩
              rw [show t + 1 + 1 + 1 = t + 3 by omega] at q3
              pow_facts
              omega
  · intro h1
    simp only at h1 ⊢
    rw [hB]
    have := f7
    omega

/-- **View B**: the word `[1, 1, x]` collides into `3 1…1 2`, one bit wider. -/
theorem J3_B {W W' : List Nat} {t : Nat} {G0 G' : List Nat}
    (hJ : J3 ⟨W, 1, List.replicate t 2 ++ 1 :: G0⟩) (hW' : goodH W') (hev : ev W' = false)
    (hw0 : wn W = 3) (hw : wn W' + 2 = 2 ^ (bw W + 1)) (hB : bw W' = bw W + 1)
    (r1 : nmis G' ≤ 2) (r3 : 2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3)
    (r4 : mc (mres G') ≠ 1) (r5 : mc (mres G') = 2 ∨ lowv 1 G' = 1)
    (r9 : mc (mres2 G') = 2 ∨ (mc (mres G0) ≠ 2 ∧ 1 ≤ kn0 G0)) :
    J3 ⟨W', 1, G'⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre1 hJ
  obtain ⟨-, -, -, -, -, -, f7⟩ := one_facts t G0
  have hK := vh_K G' 1 (Nat.le_refl 1)
  simp only [Nat.sub_self, Nat.zero_add] at hK
  have hb := pow_succ2 (bw W)
  have hb2 := pow_succ2 (bw W + 1)
  have hpos := Nat.one_le_two_pow (n := t + 1)
  have hpos2 := Nat.one_le_two_pow (n := bw W)
  have hBW := wn_ltH p6
  have hm2 : mres2 G' = none := by
    cases e2 : mres2 G' with
    | none => rfl
    | some r2 =>
      exfalso
      have := mres2_lt e2
      rw [e2] at r9; simp only [mc_some] at r9
      rcases r9 with r9 | ⟨r9a, r9b⟩
      · omega
      · rcases p4 with p4 | ⟨p4a, p4b⟩
        · rw [p4] at r9a; simp at r9a
        · have := pow_le (show t + 4 ≤ t + 1 + kn0 G0 + 2 by omega)
          pow_facts
          omega
  refine ⟨⟨hW', Nat.le_refl 1, r1, ?_, fun h => by rw [hev] at h; cases h⟩, ?_⟩
  · simp only
    rw [hB, hm2]
    cases e : mres G' with
    | none =>
      have hv := vh_aligned G' 1 e
      simp only [Jg]
      exact ⟨by omega, fun _ => by omega⟩
    | some r =>
      have hr := mres_lt e
      rw [e] at r4 r5; simp only [mc_some] at r4 r5
      rcases (by omega : r = 0) with rfl
      simp only [Jg]
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (psum G') (bw W + 1) with h | h
      · omega
      · exfalso; have := pow_le h; omega
  · intro h1; simp only at h1; rw [h1] at r4; simp at r4

/-- **View F**: the word `[3, x]` collides into `1…1 2`, number `2 ^ B - 1`; the post counter is aligned. -/
theorem J3_F {W W' : List Nat} {t : Nat} {G0 G' : List Nat}
    (hJ : J3 ⟨W, 1, List.replicate t 2 ++ 1 :: G0⟩) (hW' : goodH W') (hev : ev W' = false)
    (hw0 : wn W = 2) (hw : wn W' + 1 = 2 ^ bw W) (hB : bw W' = bw W)
    (hX : 2 * (wn W + 2 * vh 1 (List.replicate t 2 ++ 1 :: G0)) ≤ 2 ^ (bw W + 1) + 2 ^ (t + 3))
    (r1 : nmis G' ≤ 2) (r2 : vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2)
    (r4 : mc (mres G') = 2 ∨ mc (mres G0) ≠ 2) :
    J3 ⟨W', 1, G'⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre1 hJ
  obtain ⟨-, -, -, -, -, -, f7⟩ := one_facts t G0
  have hb := pow_succ2 (bw W)
  have hpos := Nat.one_le_two_pow (n := t + 1)
  have hBW := wn_ltH p6
  have hK0 := vh_K G0 (t + 2) (by omega)
  have hG0 : mres G0 = none := by
    rcases p4 with p4 | ⟨p4a, p4b⟩
    · exact p4
    · exfalso
      have := pow_le (show t + 3 ≤ t + 1 + kn0 G0 + 2 by omega)
      pow_facts
      omega
  have hm : mres G' = none := by
    rw [hG0] at r4; simp only [mc_none] at r4
    cases e : mres G' with
    | none => rfl
    | some r => rw [e] at r4; have := mres_lt e; simp at r4; omega
  have ht : t + 3 ≤ bw W + 1 := by
    rcases Nat.lt_or_ge (bw W + 1) (t + 3) with h | h
    · exfalso
      have := pow_le (show bw W + 2 ≤ t + 3 by omega)
      have := pow_le (show t + 1 ≤ t + 2 - 1 + psum G0 by omega)
      pow_facts
      omega
    · exact h
  have hv := vh_aligned G' 1 hm
  have hB2 : 2 ≤ bw W := by
    rcases Nat.lt_or_ge (bw W) 2 with h | h
    · rcases (by omega : bw W = 0 ∨ bw W = 1) with h | h <;> rw [h] at hBW <;> simp at hBW <;> omega
    · exact h
  have hodd : 2 ^ bw W = 2 * 2 ^ (bw W - 1) := by
    rw [← pow_succ2]; congr 1; omega
  refine ⟨⟨hW', Nat.le_refl 1, r1, ?_, fun h => by rw [hev] at h; cases h⟩, ?_⟩
  · simp only
    rw [hB, hm]
    simp only [Jg]
    have := pow_le ht
    constructor
    · omega
    · intro _; omega
  · intro h1; simp only at h1; rw [hm] at h1; cases h1

theorem F1c_shortH {W : List Nat} {a : Nat} {G : List Nat} (hW : goodH W) (ha : 1 ≤ a)
    (hK : a + psum G + nmis G ≤ bw W) : F1c ⟨W, a, G⟩ := by
  intro _
  simp only
  have h1 := wn_ltH hW
  have h2 := vh_lt G a ha
  have h3 := pow_le hK
  have h4 := pow_succ2 (bw W)
  have := Nat.one_le_two_pow (n := a - 1)
  omega

theorem Jg_grow' {r2 m1' m2' : Option Nat} {w B v K e1 e2 w' B' v' K' e1' e2' : Nat}
    (h : Jg (some 0) r2 w B v K e1 e2) (hv : v + 1 = 2 ^ e1)
    (hw' : 4 * (w - 2) ≤ w') (hB' : w' + 1 ≤ 2 ^ B') (hKB : K' + 1 ≤ B')
    (hv' : v' + 1 ≤ 2 ^ e1') (he' : e1' ≤ e2') (hvK : v' + 1 ≤ 2 ^ K')
    (h2 : m2' ≠ none → m2' = some 1 ∧ r2 = some 1 ∧ e2' ≤ e2 ∧ e1 + 2 ≤ e2)
    (hm1 : ∀ r, m1' = some r → r ≤ 1) :
    Jg m1' m2' w' B' v' K' e1' e2' := by
  have hKB2 := pow_le hKB
  have hK2 := pow_succ2 K'
  have hB2 := pow_succ2 B'
  have hU : w' + 2 * v' ≤ 2 ^ (B' + 1) + 1 := by omega
  have fuel : m2' ≠ none → 2 ^ (e2 + 2) + 1 ≤ w' := by
    intro hm
    obtain ⟨-, hr, -, he⟩ := h2 hm
    subst hr
    simp only [Jg] at h
    obtain ⟨-, -, -, -, hb⟩ := h
    have h3 := hb he
    have := pow_le (show e1 + 2 ≤ e2 by omega)
    have := pow_succ2 e1; have := pow_succ4 e1; have := pow_succ2 e2; have := pow_succ4 e2
    omega
  match m1', m2', hm1 with
  | none, _, _ => simp only [Jg]; have := Nat.one_le_two_pow (n := B'); omega
  | some 0, none, _ => simp only [Jg]; omega
  | some (_ + 1), none, _ => simp only [Jg]; omega
  | some 0, some r, _ =>
    obtain ⟨hr, -, he2, -⟩ := h2 (by simp)
    have hf := fuel (by simp)
    simp only [Option.some.injEq] at hr
    simp only [Jg]
    have := pow_le (show e1' + 1 ≤ e2 + 2 by omega)
    have := pow_le (show e2' + 1 ≤ e2 + 2 by omega)
    exact ⟨hr, hU, by omega, by omega, fun _ => by omega⟩
  | some (r + 1), some r', hm =>
    obtain ⟨hr, -, he2, -⟩ := h2 (by simp)
    have hf := fuel (by simp)
    simp only [Option.some.injEq] at hr
    simp only [Jg]
    have := pow_le (show e2' + 2 ≤ e2 + 2 by omega)
    exact ⟨hr, hU, by omega, by omega⟩

/-- **The collisions on a gap 0**: the word grows by at least three bits. -/
theorem J3_g0 {W W' : List Nat} {t : Nat} {G0 : List Nat} {a' : Nat} {G' : List Nat} {E : Nat}
    (hJ : J3 ⟨W, 1, List.replicate t 2 ++ 0 :: G0⟩) (hW' : goodH W') (hev : ev W' = false)
    (hE : 3 ≤ E) (hw : 2 ^ E * (wn W - 2) ≤ wn W') (hB : bw W' = bw W + E)
    (ha' : 1 ≤ a') (r1 : a' + psum G' ≤ 1 + t + psum G0) (r2 : nmis G' ≤ 2)
    (r3 : mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres G0) = 1 ∧
      a' + kn20 G' ≤ t + 1 + kn0 G0 ∧ 2 ≤ kn0 G0)) :
    J3 ⟨W', a', G'⟩ := by
  obtain ⟨⟨hW, -, hn, hG, -⟩, -⟩ := hJ
  simp only at hW hn hG
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zero_facts t G0
  rw [z3, z4, z2, z5] at hG
  have hKB := Jg_K hG (by simp)
  rw [z6] at hKB
  have hwl := wn_ltH hW'
  have h8 := pow_le hE
  simp only [show 2 ^ 3 = 8 from rfl] at h8
  have hw4 : 4 * (wn W - 2) ≤ wn W' := by
    have := Nat.mul_le_mul_right (wn W - 2) h8
    omega
  refine ⟨⟨hW', ha', r2, ?_, fun h => by rw [hev] at h; cases h⟩, ?_⟩
  · simp only
    have hv' := lowv_lt1 G' ha'
    have hk' := knext_le G' a'
    have hk2 := knext2_ge G' a'
    refine Jg_grow' (e1 := t + 1) hG (by omega) hw4 hwl (by omega) hv' hk2
      (by have := pow_le hk'; omega) ?_ (fun r e => mres_lt e)
    intro hm
    rcases r3 with r3 | ⟨r3a, r3b, r3c, r3d⟩
    · cases e : mres2 G' with
      | none => exact absurd e hm
      | some r => rw [e] at r3; have := mres2_lt e; simp at r3; omega
    · cases e : mres2 G' with
      | none => exact absurd e hm
      | some r =>
        rw [e] at r3a; simp only [mc_some] at r3a; subst r3a
        cases e0 : mres G0 with
        | none => rw [e0] at r3b; simp at r3b
        | some r0 =>
          rw [e0] at r3b; simp only [mc_some] at r3b; subst r3b
          rw [knext2_eq, knext_eq]
          exact ⟨rfl, rfl, by omega, by omega⟩
  · apply F1c_shortH hW' ha'
    rw [hB]; omega

/-- **The one-unit anomaly** `[1, y]`: the word becomes `[6]` or `5 1…1 2`, one bit wider and 4 short of full. -/
theorem J3_anu {W W' : List Nat} {G G' : List Nat}
    (hJ : J3 ⟨W, 1, G⟩) (hl : nmis G + 2 * nz G ≤ 1) (hW' : goodH W') (hev : ev W' = false)
    (hw0 : wn W = 1) (hw : wn W' + 4 = 2 ^ (bw W + 1)) (hB : bw W' = bw W + 1)
    (r1 : nmis G' ≤ 2) (r2 : vh 1 G' ≤ vh 1 G + 2)
    (r3 : mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 G + 3)
    (r4 : mc (mres G') ≠ 2) (r5 : lowv 1 G' = 1) (r7 : mc (mres G') = 1 ∨ mc (mres2 G') = 2)
    (r8 : mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G) ∧ kn20 G' + 1 ≤ kn0 G)) :
    J3 ⟨W', 1, G'⟩ := by
  obtain ⟨⟨hW, -, hn, hG, -⟩, hF⟩ := hJ
  simp only at hW hn hG hF
  have hb := pow_succ2 (bw W)
  have hb2 := pow_succ2 (bw W + 1)
  have hpos2 := Nat.one_le_two_pow (n := bw W)
  have hm2 : mres2 G = none := mres2_none (by omega)
  rw [hm2] at hG
  -- before: the fuel counter is at most one and a half times the word's width
  have hvh : 2 * vh 1 G ≤ 2 ^ (bw W + 1) + 2 ^ bw W ∧
      (mres G = none ∨ (mres G = some 1 ∧ 1 + psum G ≤ bw W ∧ knext 1 G ≤ 1 + psum G)) := by
    have hk := knext_le G 1
    cases e : mres G with
    | none =>
      rw [e] at hG; simp only [Jg] at hG
      rw [vh_aligned G 1 e]; exact ⟨by omega, Or.inl rfl⟩
    | some r =>
      have hr := mres_lt e
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have := nz_pos e; omega
      · have h3 := hF e
        simp only at h3
        rw [e] at hG; simp only [Jg] at hG
        exact ⟨by omega, Or.inr ⟨rfl, by omega, hk⟩⟩
  obtain ⟨hv1, hv2⟩ := hvh
  have hK := vh_K G' 1 (Nat.le_refl 1)
  simp only [Nat.sub_self, Nat.zero_add] at hK
  refine ⟨⟨hW', Nat.le_refl 1, r1, ?_, fun h => by rw [hev] at h; cases h⟩, ?_⟩
  · simp only
    rw [knext_eq, knext2_eq, r5, hB]
    cases e : mres G' with
    | none => rw [e] at r4; simp at r4
    | some r =>
      have hr := mres_lt e
      rw [e] at r7 r3; simp only [mc_some] at r7 r3
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · have e2 : mres2 G' = none := by
          cases e2 : mres2 G' with
          | none => rfl
          | some r2 => rw [e2] at r7; have := mres2_lt e2; simp at r7; omega
        rw [e2]; simp only [Jg]
        refine ⟨by omega, ?_⟩
        rcases Nat.lt_or_ge (psum G') (bw W + 1) with h | h
        · omega
        · exfalso; have := pow_le h; omega
      · have hK1 := vh_K1 G' 1 (Nat.le_refl 1) e
        have hp : 1 + psum G' ≤ bw W + 1 := by
          rcases Nat.lt_or_ge (psum G') (bw W + 1) with h | h
          · omega
          · exfalso; have := pow_le (show bw W + 2 ≤ 1 + psum G' by omega); pow_facts; omega
        cases e2 : mres2 G' with
        | none => simp only [Jg]; omega
        | some r2 =>
          rw [e2] at r8; simp only [mc_some] at r8
          have := mres2_lt e2
          rcases r8 with r8 | ⟨r8a, r8b⟩
          · omega
          · rcases hv2 with hv2 | ⟨hv2a, hv2b, hv2c⟩
            · rw [hv2] at r8a; simp at r8a; omega
            · rw [hv2a] at r8a; simp only [mc_some] at r8a
              subst r8a
              rw [knext_eq] at hv2c
              simp only [Jg]
              have q1 := pow_le (show 1 + kn20 G' + 2 ≤ bw W + 1 by omega)
              have q2 := pow_le (show 2 ≤ 1 + kn0 G' + 1 by omega)
              refine ⟨by simp, by omega, by omega, ?_⟩
              pow_facts
              omega
  · intro h1
    simp only at h1 ⊢
    rw [hB]
    pow_facts
    omega

end H65140

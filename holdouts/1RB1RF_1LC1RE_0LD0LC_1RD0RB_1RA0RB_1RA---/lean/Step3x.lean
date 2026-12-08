import Step3w
import RowsA0
import RowsA1
import RowsB0
import RowsB1
import RowsC0
import RowsC1
import RowsD0
import RowsD1
import RowsF0
import RowsF1
import RowsG00
import RowsG10
import RowsX
set_option linter.unusedSimpArgs false

/-! # The fuel invariant `J3` is kept by every step of `xstep` outside the exceptions -/

namespace H65140
open TM

theorem w2_single {W : List Nat} (hW : goodW W) (hw : wshape W = true) {z : Nat} (h : phi (phi W) = [z]) :
    ∃ x, W = [3, x] := by
  match W, hW, hw with
  | b :: x :: V, hW, hw =>
    simp only [wshape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    rcases hw with ⟨hb, hb3⟩ | ⟨⟨rfl, hx⟩, hV⟩
    · by_cases e3 : b = 3
      · subst e3; rw [phi2_three] at h
        simp only [List.cons.injEq] at h
        exact ⟨x, by rw [h.2]⟩
      · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 5 := ⟨(b - 5) / 2, by omega⟩
        rw [phi2_big] at h; simp at h
    · cases V with
      | nil => simp at hV
      | cons y V =>
        obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
        rw [phi2_one] at h
        simp [List.replicate_succ] at h

/-- The second pending gap of a `J2` configuration is never a gap of residue 0. -/
theorem J2_m2 {W : List Nat} {t hh : Nat} {G0 : List Nat} (hJ : J2 ⟨W, 1, List.replicate t 2 ++ hh :: G0⟩)
    (hh1 : hh ≤ 1) : mres G0 ≠ some 0 := by
  intro e
  obtain ⟨-, -, -, hG, -⟩ := hJ
  simp only at hG
  rw [mres_rep2, mres_mis _ (by omega), mres_rep2', mres2_mis _ (by omega), e] at hG
  rcases (by omega : hh = 0 ∨ hh = 1) with rfl | rfl <;> simp [Jg] at hG

theorem mc_ne0 {G : List Nat} (h : mres G ≠ some 0) : mc (mres G) ≠ 0 := by
  cases e : mres G with
  | none => simp
  | some r => rw [e] at h; simp only [mc_some]; intro h0; subst h0; exact h rfl

theorem ev_app_head {C X : List Nat} (hX : ev X = false) (hX0 : X ≠ []) (hC : C.headD 1 % 2 = 1) :
    ev (C ++ X) = false := by
  cases C with
  | nil => simpa using hX
  | cons c C => simp only [List.headD] at hC; exact ev_cons_odd hC

/-- **The collisions**: from a `J3` configuration outside the exceptions, `xc` gives a `J3` configuration. -/
theorem J3_xc {W G G0 : List Nat} {t hh : Nat} {c' : AC}
    (hJ : J3 ⟨W, 1, G⟩) (hX : ¬ Xe ⟨W, 1, G⟩) (hWg : goodW W) (hw : wshape W = true)
    (e : lead2 G = (t, hh :: G0)) (hh1 : hh ≤ 1)
    (hc : xc (t / 2) (t % 2) hh (phi (phi W)) (rl G0) = some c') (hgood : goodH c'.W) : J3 c' := by
  have hG : G = List.replicate t 2 ++ hh :: G0 := by
    have := lead2_spec G; rw [e] at this; exact this
  subst hG
  have hok := okS_rl G0
  have hfl := flat_rl G0
  have hn0 : nmis G0 ≤ 1 := by
    have := hJ.1.2.2.1; simp only at this
    simp [nmis_append, nmis_rep, nmis, show hh % 3 ≠ 2 by omega] at this; omega
  have hm0 := mc_ne0 (J2_m2 hJ.1 hh1)
  obtain ⟨q1, q2, q3⟩ := wn_phi2 hWg (wn_ge2_of_wshape hWg hw)
  generalize hP : phi (phi W) = W2 at hc q1 q2 q3
  unfold xc at hc
  cases ez : zs (rl G0) with
  | some r =>
    exfalso
    obtain ⟨u, S'⟩ := r
    have := zs_spec ez
    rw [hfl] at this
    apply J2_m2 hJ.1 hh1
    rw [this, mres_rep2, mres_mis _ (by decide)]
  | none =>
    rw [ez] at hc
    simp only at hc
    have hts : t = 2 * (t / 2) + t % 2 := by omega
    by_cases hg : hh = 0
    · -- a gap 0
      subst hg
      rw [if_pos rfl] at hc
      obtain ⟨⟨C, a', G', j⟩, er, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [res] at hgood ⊢
      have key : j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + t + psum G0 ∧
          nmis G' ≤ 2 ∧ (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres G0) = 1 ∧
            a' + kn20 G' ≤ t + 1 + kn0 G0 ∧ 2 ≤ kn0 G0)) := by
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · rw [hp] at er; simp only [xg0] at er
          have := xg00_rows er hok (by rw [hfl]; exact hn0) ez (by rw [hfl]; exact hm0)
          rw [hfl] at this
          refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, by omega, this.2.2.2.2.2.1, ?_⟩
          rcases this.2.2.2.2.2.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩
        · rw [hp] at er; simp only [xg0] at er
          have := xg10_rows er hok (by rw [hfl]; exact hn0) ez (by rw [hfl]; exact hm0)
          rw [hfl] at this
          refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, by omega, this.2.2.2.2.2.1, ?_⟩
          rcases this.2.2.2.2.2.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, h.2.1, by omega, h.2.2.2⟩
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
      obtain ⟨a1, a2, a3⟩ := addj_facts k1 q3
      obtain ⟨b1, -, b3, -⟩ := wn_app C a3
      refine J3_g0 hJ hgood (ev_app_head (ev_of_goodW q3 k1) a3 k2) k3 ?_ (by rw [b3, a2, ← q2]; omega)
        k4 k5 k6 k7
      rw [a1] at b1
      rw [Nat.pow_add, Nat.mul_assoc, show wn W - 2 = wn W2 by omega]
      exact b1
    · -- a gap 1
      have hg1 : hh = 1 := by omega
      subst hg1
      rw [if_neg (by decide)] at hc
      obtain ⟨⟨k, n, V⟩, ew⟩ := Option.isSome_iff_exists.mp (wv_total q3)
      rw [ew] at hc
      simp only at hc
      obtain ⟨⟨C, a', G', j⟩, er, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [res] at hgood ⊢
      obtain ⟨hW2, hk, hV⟩ := wv_spec ew
      have hVg := wv_good q3 ew
      have hX' : ¬ Xc3 ⟨W, 1, List.replicate t 2 ++ 1 :: G0⟩ := fun h => hX (Or.inr h)
      obtain ⟨-, f2, -, -, -, -, -⟩ := one_facts t G0
      have hn0' : nmis (flat (rl G0)) ≤ 1 := by rw [hfl]; exact hn0
      have hm0' : mc (mres (flat (rl G0))) ≠ 0 := by rw [hfl]; exact hm0
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · -- view A
        have hVg' : goodW V := (hVg.resolve_left (by decide)).2
        obtain ⟨w1, w2, w3⟩ := wordA n hVg'
        rw [← hW2] at w1 w2
        have rows : C = 1 :: List.replicate n 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
            vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2 ∧
            (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3) ∧
            mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧ psum G' ≤ t + psum G0 + 2 ∧
            (mc (mres G') ≠ 1 ∨ t + 1 ≤ kn0 G') ∧ (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
            (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) := by
          rcases Nat.mod_two_eq_zero_or_one t with hp | hp <;> rw [hp] at er <;> simp only [xwk] at er
          · have := xg01A_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) = t by omega] at this; exact this
          · have := xg11A_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) + 1 = t by omega] at this; exact this
        obtain ⟨rfl, rfl, rfl, r1, r2, r3, r4, r5, -, r6, r7, r8⟩ := rows
        exact J3_ACD hJ hgood w3 (by omega) (by omega) r1 r2 r3 r4 r5 r6 r7 r8
      · -- view B
        have hV0 := hV (Or.inl rfl); subst hV0
        obtain ⟨w0, w1, w2, w3⟩ := wordB n
        rw [← hW2] at w0 w1 w2
        have rows : C = 3 :: List.replicate n 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
            vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2 ∧
            2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3 ∧
            mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧ psum G' ≤ t + psum G0 + 2 ∧
            (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) ∧
            (mc (mres2 G') = 2 ∨ (mc (mres G0) ≠ 2 ∧ 1 ≤ kn0 G0)) := by
          rcases Nat.mod_two_eq_zero_or_one t with hp | hp <;> rw [hp] at er <;> simp only [xwk] at er
          · have := xg01B_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) = t by omega] at this; exact this
          · have := xg11B_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) + 1 = t by omega] at this; exact this
        obtain ⟨rfl, rfl, rfl, r1, -, r3, r4, r5, -, -, r9⟩ := rows
        exact J3_B hJ hgood w3 (by omega) (by rw [← q2]; exact w1) (by omega) r1 r3 r4 r5 r9
      · -- view C
        have hVg' : goodW V := (hVg.resolve_left (by decide)).2
        obtain ⟨w1, w2, w3⟩ := wordC hVg'
        rw [show wpre 2 n = wpre 2 0 from rfl] at hW2
        rw [← hW2] at w1 w2
        have rows : C = [] ∧ j = 4 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
            vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2 ∧
            (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3) ∧
            mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧ psum G' ≤ t + psum G0 + 2 ∧
            (mc (mres G') ≠ 1 ∨ t + 1 ≤ kn0 G') ∧ (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
            (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) := by
          rcases Nat.mod_two_eq_zero_or_one t with hp | hp <;> rw [hp] at er <;> simp only [xwk] at er
          · have := xg01C_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) = t by omega] at this; exact this
          · have := xg11C_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) + 1 = t by omega] at this; exact this
        obtain ⟨rfl, rfl, rfl, r1, r2, r3, r4, r5, -, r6, r7, r8⟩ := rows
        exact J3_ACD hJ hgood w3 (by omega) (by omega) r1 r2 r3 r4 r5 r6 r7 r8
      · -- view D
        have hVg' : goodW V := (hVg.resolve_left (by decide)).2
        obtain ⟨w1, w2, w3⟩ := wordD n hVg'
        rw [← hW2] at w1 w2
        have rows : C = 3 :: List.replicate n 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
            vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2 ∧
            (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 3) ∧
            mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧ psum G' ≤ t + psum G0 + 2 ∧
            (mc (mres G') ≠ 1 ∨ t + 1 ≤ kn0 G') ∧ (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
            (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) := by
          rcases Nat.mod_two_eq_zero_or_one t with hp | hp <;> rw [hp] at er <;> simp only [xwk] at er
          · have := xg01D_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) = t by omega] at this; exact this
          · have := xg11D_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) + 1 = t by omega] at this; exact this
        obtain ⟨rfl, rfl, rfl, r1, r2, r3, r4, r5, -, r6, r7, r8⟩ := rows
        exact J3_ACD hJ hgood w3 (by omega) (by omega) r1 r2 r3 r4 r5 r6 r7 r8
      · -- view E: impossible
        exfalso
        have hV0 := hV (Or.inr (Or.inl rfl)); subst hV0
        have e0 : wn W2 = 0 := by rw [hW2]; rfl
        have e1 : bw W2 = 0 := by rw [hW2]; rfl
        have := wn_lt hWg
        rw [← q2, e1] at this
        simp at this; omega
      · -- view F
        have hV0 := hV (Or.inr (Or.inr rfl)); subst hV0
        obtain ⟨w0, w1, w2, w3⟩ := wordF n
        rw [← hW2] at w0 w1 w2
        have rows : C = List.replicate (n + 1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
            vh 1 G' ≤ vh 1 (List.replicate t 2 ++ 1 :: G0) + 2 ∧
            mc (mres G') ≠ 0 ∧ (mc (mres G') = 2 ∨ mc (mres G0) ≠ 2) ∧ psum G' ≤ t + psum G0 + 2 ∧
            (mc (mres G') ≠ 1 ∨ t + 1 ≤ kn0 G') ∧ (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
            (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres G0) ∧ kn20 G' ≤ t + kn0 G0)) := by
          rcases Nat.mod_two_eq_zero_or_one t with hp | hp <;> rw [hp] at er <;> simp only [xwk] at er
          · have := xg01F_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) = t by omega] at this; exact this
          · have := xg11F_rows er hok hn0' ez hm0'
            rw [hfl, show 2 * (t / 2) + 1 = t by omega] at this; exact this
        obtain ⟨rfl, rfl, rfl, r1, r2, -, r4, -⟩ := rows
        -- the word was `[3, x]`, so the exception `Xc3` bounds the fuel
        obtain ⟨x, rfl⟩ := w2_single hWg hw (z := 2 * n + 4) (by rw [hP, hW2]; rfl)
        have hX3 : 2 * (wn [3, x] + 2 * vh 1 (List.replicate t 2 ++ 1 :: G0)) ≤ 2 ^ (bw [3, x] + 1) + 2 ^ (t + 3) := by
          rcases Nat.lt_or_ge (2 ^ (bw [3, x] + 1) + 2 ^ (t + 3)) (2 * (wn [3, x] + 2 * vh 1 (List.replicate t 2 ++ 1 :: G0))) with h | h
          · exfalso; apply hX'
            refine ⟨x, t, G0, rfl, rfl, ?_, ?_⟩
            · exact e
            · simp only; rw [f2]; exact h
          · exact h
        exact J3_F hJ hgood w3 (by omega) (by rw [← q2]; exact w1) (by omega) hX3 r1 r2 r4

end H65140

import CollatzLHard.Prop1B

/-!
# Proposition 1 (a controlled adjacent swap), with explicit scales

`prop1_explicit`: from a list at an instruction boundary, two programs with the same chunk lengths and centering
parameters, differing only in the residue of one chunk, send the list to `Y` and to `Y ∘ swap`, where `Y` again
satisfies the boundary condition and the history bound.  All scale conditions are explicit hypotheses.
-/

namespace Collatz.Adic

open Finset

theorem sw_expo (r : Z2) (Pl : List Chunk) (hs : ssum Pl = 0) (y : Rec) :
    y.2 - 3 ≤ (runRec ((7, 3, r) :: Pl) y).2 ∧ (runRec ((7, 3, r) :: Pl) y).2 ≤ y.2 + 4 + len Pl := by
  have h := runRec_expo ((7, 3, r) :: Pl) y
  rw [ssum_cons, hs, len_cons] at h
  simp only at h
  constructor <;> omega

/-- **Proposition 1** with explicit scale conditions. -/
theorem prop1_explicit {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    (hL25 : 25 ≤ L) {CU : ℝ} (hCU : 0 ≤ CU) (hU : CoalescenceU CU)
    {m : ℕ} (hm2 : 2 * m ≤ w) (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (D : ℝ) (R : ℕ) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (K Vm : ℝ) (hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K) (hVm : Vm = (K / ρ) ^ 2 + K)
    (hRD : (R : ℝ) ≤ D) (hRL : (L : ℝ) + 2 * E < R) (hDL : (L : ℝ) + 2 * E < D / 2 - R / 2)
    (hwin : (m + 1) * D + E + R ≤ (w ^ C : ℕ))
    (N1 : ℕ) (hN1 : 0 < N1) (hspeed : 4 * (m * D) ≤ ρ * N1)
    (dmax Bc Λ2 : ℕ) (hdmax : (R : ℝ) + 2 * E ≤ dmax)
    (hBc : (3 * (3 / 2 : ℝ) ^ L + 2 * (3 / 2) ^ L) * (1 + 3 ^ dmax) ≤ Bc)
    (hΛ2 : 200 * (1 + dmax + Nat.log 2 (2 + Bc)) ^ 2 ≤ Λ2)
    (Emax : ℕ) (hEmax : m * D + 2 * (E + Λ2) ≤ Emax)
    (hRV : (L : ℝ) + 2 * Real.sqrt Vm < R) (hR7 : 7 + 2 * (R : ℝ) ≤ 4 * R) (N3 : ℕ)
    (hsep : 2 * (7 + 2 * R + N3 * L / 2) + L + 2 * (E + Λ2 + 4 + 2 * R) < D / 2 - R / 2)
    (hw2 : m * D + D / 2 + (E + Λ2 + 4 + 2 * R) + (7 + 2 * R + N3 * L / 2) ≤ (w ^ C : ℕ))
    (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (hev : 2 ∣ n1 + n2) (T1 T2 : ℝ) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Gap0 : ℕ) (hG0 : 4 * (R : ℝ) + Real.sqrt Vm ≤ Gap0)
    (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax)
    (hnum : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (CU * (1 + Pmax + Real.sqrt (2 * ((7 + 2 * R + N3 * L : ℕ) + n1 +
        ((7 + 2 * R + N3 * L : ℕ) + n1 + Emax) + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2)
    (N5 Nh : ℕ) (hN5 : 0 < N5) (hspeed5 : 4 * (m * D) ≤ ρ * N5)
    (h5a : (L : ℝ) + 2 * E + 2 * ((E + Λ2 + 4 + 2 * R) + 7 + 2 * R + N3 * L / 2 + T1 + T2) < D / 2 - R / 2)
    (h5b : (L : ℝ) + 2 * E + 2 * Real.sqrt Vm + 2 * (T1 + T2) < R + ρ * N3 / 8)
    (h5d : m * D + D / 2 + ((E + Λ2 + 4 + 2 * R) + 7 + 2 * R + N3 * L / 2 + T1 + T2) + E ≤ (w ^ C : ℕ))
    (hER : E ≤ R / 10)
    (hNh : (3 / 2 : ℝ) ^ (N3 * L + (n1 + n2)) *
      ((3 / 2) ^ (7 + 2 * R) * ((3 / 2) ^ Λ2 * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) + 1) + 1) ≤
        2 ^ (N5 + Nh) * (3 / 2) ^ L)
    (x : Fin m → Rec) (hx : Bdry D R x) (hβ : HistB x (3 * (3 / 2) ^ L)) :
    ∃ (Pre Post : List Chunk) (r0 r1 : Z2) (Y : Fin m → Rec),
      runList (Pre ++ (7, 3, r0) :: Post) x = Y ∧
      runList (Pre ++ (7, 3, r1) :: Post) x = Y ∘ Equiv.swap lo hi ∧
      Bdry D R Y ∧ HistB Y (3 * (3 / 2) ^ L) ∧
      len (Pre ++ (7, 3, r0) :: Post) ≤ N1 * L + Λ2 + 7 + 2 * R + N3 * L + (n1 + n2) + (N5 + Nh) * L := by
  have hmw : m ≤ w := by omega
  have hβ0 : (0 : ℝ) ≤ 3 * (3 / 2) ^ L := by positivity
  obtain ⟨P1, P2, r0, a, Pl, hP1len, hP1ch, hP2len, hs2, hPllen, hsl, ha, hpos2, hβ2, e1, e2, e3⟩ :=
    prop1_front hS hρ hL hL25 hmw lo hi hhi D R E δ hδ hE hRD hRL hDL hwin N1 hN1 hspeed dmax Bc Λ2 hdmax hβ0
      hBc hΛ2 x hx hβ
  set x2 := runList (P1 ++ P2) x with hx2
  set u := runList ((7, 3, r0) :: Pl) x2 with hu
  set v' := runList ((7, 3, r0 + p3 (-a)) :: Pl) x2 with hv'
  set v := v' ∘ Equiv.swap lo hi with hv
  have hvv : v' = v ∘ Equiv.swap lo hi := by funext i; simp [hv]
  have hvlo : v lo = u lo := by simp only [hv, Function.comp, Equiv.swap_apply_left]; exact e1.symm
  have hvhi : v hi = u hi := by simp only [hv, Function.comp, Equiv.swap_apply_right]; exact e2.symm
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hPl : ((len Pl : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast hPllen
  -- positions after the launch
  have hposu : ∀ i, |((u i).2 : ℝ) - grid D R lo i| ≤ E + Λ2 + 4 + 2 * R := by
    intro i
    have s := sw_expo r0 Pl hsl (x2 i)
    have s1 : (((x2 i).2 : ℤ) : ℝ) - 3 ≤ ((u i).2 : ℝ) := by exact_mod_cast s.1
    have s2 : ((u i).2 : ℝ) ≤ (x2 i).2 + 4 + len Pl := by exact_mod_cast s.2
    have p := abs_le.mp (hpos2 i)
    rw [abs_le]; constructor <;> linarith
  have hsp : ∀ i, (i ≠ lo ∧ i ≠ hi) → v i = v' i := by
    intro i hi'; simp only [hv, Function.comp]; rw [Equiv.swap_apply_of_ne_of_ne hi'.1 hi'.2]
  have hcp : ∀ i, |((v i).2 : ℝ) - (u i).2| ≤ 7 + 2 * R := by
    intro i
    by_cases hi' : i ≠ lo ∧ i ≠ hi
    · rw [hsp i hi']
      have s := sw_expo r0 Pl hsl (x2 i)
      have t := sw_expo (r0 + p3 (-a)) Pl hsl (x2 i)
      have : |(((v' i).2 - (u i).2 : ℤ) : ℝ)| ≤ 7 + len Pl := by
        have : |(v' i).2 - (u i).2| ≤ 7 + len Pl := by
          rw [abs_le]; constructor <;> simp only [hv', hu, runList_apply] <;> omega
        exact_mod_cast this
      push_cast at this; linarith
    · have : v i = u i := by
        by_cases h1 : i = lo
        · rw [h1, hvlo]
        · have h2 : i = hi := by by_contra h2; exact hi' ⟨h1, h2⟩
          rw [h2, hvhi]
      rw [this]; simp; positivity
  -- the spectators' two starting values
  have hu0 : ∀ i, (i ≠ lo ∧ i ≠ hi) → u i = runRec ((7, 3, r0) :: Pl) ((x2 i).1, (x2 i).2) := fun i _ => rfl
  have hv0 : ∀ i, (i ≠ lo ∧ i ≠ hi) →
      v i = runRec ((7, 3, r0) :: Pl) ((x2 i).1 + p3 ((x2 i).2 - a), (x2 i).2) := by
    intro i hi'
    rw [hsp i hi']
    show runRec Pl (chunkRec 7 3 (r0 + p3 (-a)) (x2 i)) = runRec Pl (chunkRec 7 3 r0 _)
    rw [show x2 i = ((x2 i).1, (x2 i).2) from rfl, switch_shift]
  have he : ∀ i, (i ≠ lo ∧ i ≠ hi) → |(x2 i).2 - a| ≤ Emax := by
    intro i _
    have p1 := abs_le.mp (hpos2 i); have p2 := abs_le.mp (hpos2 lo)
    have hD0 : 0 ≤ D := hR0.trans hRD
    have g1 := abs_le.mp (grid_near D R hR0 hRD lo i)
    have g2 := abs_le.mp (grid_near D R hR0 hRD lo lo)
    obtain ⟨c1, c2⟩ := idx_range D hD0 i
    obtain ⟨d1, d2⟩ := idx_range D hD0 lo
    have : |(((x2 i).2 - a : ℤ) : ℝ)| ≤ Emax := by
      rw [← ha]; push_cast; rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  have hLQ0 : len ((7, 3, r0) :: Pl) ≤ 7 + 2 * R := by rw [len_cons]; simp only; omega
  -- the history bound before Step 3
  set β2 : ℝ := (3 / 2) ^ (7 + 2 * R) * ((3 / 2) ^ Λ2 * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) + 1)
  have hβx2 : 0 ≤ (3 / 2 : ℝ) ^ Λ2 * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) := by positivity
  have hβu : HistB u β2 := by
    have h := histB_run ((7, 3, r0) :: Pl) hβ2 hβx2
    refine histB_mono h ?_
    have : (3 / 2 : ℝ) ^ len ((7, 3, r0) :: Pl) ≤ (3 / 2) ^ (7 + 2 * R) := pow_le_pow_right₀ (by norm_num) hLQ0
    have : (3 / 2 : ℝ) ^ len ((7, 3, r0) :: Pl) * ((3 / 2) ^ Λ2 * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) + 1) ≤
        β2 := mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  obtain ⟨PostB, Y, hYu, hYv, hYb, hYh, hYlen⟩ := prop1_back hS hρ hL hL25 hCU hU hm2 u v lo hi hhi hvlo hvhi
    D R hRD e3 (E + Λ2 + 4 + 2 * R) hposu hcp ((7, 3, r0) :: Pl) (7 + 2 * R) hLQ0 (fun i => (x2 i).1)
    (fun i => (x2 i).2) (fun i => (x2 i).2 - a) Emax hu0 hv0 he (by positivity) hβu E δ hδ hE K Vm hK hVm
    hRV hR7 N3 hsep hw2 n1 n2 hn1 hn2 hev T1 T2 hT1 hT2 hlow Gap0 hG0 Pmax hP hnum N5 Nh hN5 hspeed5 h5a h5b
    h5d hER
  refine ⟨P1 ++ P2, Pl ++ PostB, r0, r0 + p3 (-a), Y, ?_, ?_, hYb, ?_, ?_⟩
  · rw [show P1 ++ P2 ++ (7, 3, r0) :: (Pl ++ PostB) = (P1 ++ P2) ++ ((7, 3, r0) :: Pl) ++ PostB by simp,
      runList_append, runList_append]
    exact hYu
  · rw [show P1 ++ P2 ++ (7, 3, r0 + p3 (-a)) :: (Pl ++ PostB) =
      (P1 ++ P2) ++ ((7, 3, r0 + p3 (-a)) :: Pl) ++ PostB by simp, runList_append, runList_append]
    rw [← hx2, ← hv', hvv, runList_comp, hYv]
  · refine histB_mono hYh ?_
    have h2 : (0 : ℝ) < 2 ^ (N5 + Nh) := by positivity
    have : ((3 / 2) ^ (N3 * L + (n1 + n2)) * (β2 + 1) - 1) / 2 ^ (N5 + Nh) ≤ (3 / 2) ^ L := by
      rw [div_le_iff₀ h2]; linarith
    linarith
  · have hl1 : len P1 = N1 * L := by rw [len_const L P1 (fun ch h => (hP1ch ch h).1), hP1len]
    rw [len_append, len_cons, len_append, len_append, hl1, hYlen]
    simp only
    omega

end Collatz.Adic

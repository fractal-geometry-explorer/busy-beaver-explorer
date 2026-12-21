import CollatzLHard.Prop1A

/-!
# Proposition 1, Steps 3, 4 and 5

After the switch and launch the two settings are two lists `u, v` with the same active records and the two copies of
each spectator.  Step 3 amplifies the active gap without separating the copies, Step 4 merges every spectator with
one common block, and Step 5 restores the grid.
-/

namespace Collatz.Adic

open Finset

theorem grid_sep' (D R : ℝ) (hR : 0 ≤ R) (hRD : R ≤ D) {m : ℕ} (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (i j : Fin m) (hij : i ≠ j) (hna : ¬ ((i = lo ∧ j = hi) ∨ (i = hi ∧ j = lo))) :
    D / 2 - R / 2 ≤ |grid D R lo i - grid D R lo j| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := grid_sep D R hR hRD lo i j h (fun ⟨a, b⟩ => hna (Or.inl ⟨Fin.ext a, Fin.ext (by omega)⟩))
    rw [abs_sub_comm]; exact this.trans (le_abs_self _)
  · have := grid_sep D R hR hRD lo j i h (fun ⟨a, b⟩ => hna (Or.inr ⟨Fin.ext (by omega), Fin.ext a⟩))
    exact this.trans (le_abs_self _)

theorem min_succ_sub (n N : ℕ) : |(((min (n + 1) N : ℕ) : ℝ)) - ((min n N : ℕ) : ℝ)| ≤ 1 := by
  rcases le_or_gt N n with h | h
  · rw [min_eq_right h, min_eq_right (by omega)]; simp
  · rw [min_eq_left (by omega : n + 1 ≤ N), min_eq_left h.le]; push_cast; simp

/-- **Step 3 of Proposition 1** on the grid. -/
theorem prop1_amp {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L)
    {m : ℕ} (hm2 : 2 * m ≤ w) (u v : Fin m → Rec) (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (hvlo : v lo = u lo) (hvhi : v hi = u hi) (D : ℝ) (R : ℕ) (hRD : (R : ℝ) ≤ D)
    (hgap : (u hi).2 = (u lo).2 + R) (S2 : ℝ)
    (hpos : ∀ i, |((u i).2 : ℝ) - grid D R lo i| ≤ S2) (hcp : ∀ i, |((v i).2 : ℝ) - (u i).2| ≤ 7 + 2 * R)
    (K Vm : ℝ) (hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K) (hVm : Vm = (K / ρ) ^ 2 + K)
    (hRV : (L : ℝ) + 2 * Real.sqrt Vm < R) (hR7 : 7 + 2 * (R : ℝ) ≤ 4 * R) (N3 : ℕ)
    (hsep : 2 * (7 + 2 * R + N3 * L / 2) + L + 2 * S2 < D / 2 - R / 2)
    (hw2 : m * D + D / 2 + S2 + (7 + 2 * R + N3 * L / 2) ≤ (w ^ C : ℕ)) :
    ∃ Q3 : List Chunk, Q3.length = N3 ∧ (∀ ch ∈ Q3, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      (∀ i, |((runList Q3 u i).2 : ℝ) - (u i).2| ≤ N3 * L / 2) ∧
      (∀ i, |((runList Q3 v i).2 : ℝ) - (v i).2| ≤ N3 * L / 2) ∧
      |((runList Q3 u lo).2 : ℝ) - ((u lo).2 - ρ * N3 / 16)| ≤ Real.sqrt Vm ∧
      |((runList Q3 u hi).2 : ℝ) - ((u hi).2 + ρ * N3 / 16)| ≤ Real.sqrt Vm ∧
      ∀ i, |((runList Q3 v i).2 : ℝ) - (runList Q3 u i).2| ≤ 4 * R + Real.sqrt Vm := by
  have hm1 : 1 ≤ m := by have := hi.2; omega
  have hlh : lo ≠ hi := fun h => by have := congrArg Fin.val h; omega
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hVm0 : 0 ≤ Vm := by rw [hVm]; positivity
  set τlo : ℕ → ℝ := fun n => (u lo).2 - ρ / 16 * ((min n N3 : ℕ) : ℝ) with hτlo
  set τhi : ℕ → ℝ := fun n => (u hi).2 + ρ / 16 * ((min n N3 : ℕ) : ℝ) with hτhi
  have hτ : ∀ n, |τlo (n + 1) - τlo n| ≤ ρ / 8 ∧ |τhi (n + 1) - τhi n| ≤ ρ / 8 := by
    intro n
    have h := min_succ_sub n N3
    have e1 : τlo (n + 1) - τlo n = -(ρ / 16) * ((((min (n + 1) N3 : ℕ)) : ℝ) - ((min n N3 : ℕ) : ℝ)) := by
      simp only [hτlo]; ring
    have e2 : τhi (n + 1) - τhi n = (ρ / 16) * ((((min (n + 1) N3 : ℕ)) : ℝ) - ((min n N3 : ℕ) : ℝ)) := by
      simp only [hτhi]; ring
    rw [e1, e2, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ρ / 16)]
    constructor <;> nlinarith [abs_nonneg ((((min (n + 1) N3 : ℕ)) : ℝ) - ((min n N3 : ℕ) : ℝ))]
  have hW : (L : ℝ) ≤ 4 * R := by
    have : Real.sqrt Vm ≥ 0 := Real.sqrt_nonneg _
    linarith
  have hV0 : Vfun u v lo hi (τlo 0) (τhi 0) (4 * R) ≤ Vm := by
    have hz : ∀ i, hd (4 * R) (dd u v i) = 0 := fun i => hd_eq_zero ((hcp i).trans hR7)
    simp only [Vfun, hτlo, hτhi, hz, min_eq_left (Nat.zero_le N3)]
    simpa using hVm0
  set ρ0 : ℝ := 7 + 2 * R
  set ρg : ℝ := ρ0 + N3 * L / 2
  have hg : ∀ i, |((u i).2 : ℝ) - (u i).2| ≤ ρ0 ∧ |((v i).2 : ℝ) - (u i).2| ≤ ρ0 := by
    intro i; refine ⟨by simp; positivity, hcp i⟩
  have hgsep : ∀ i i', i ≠ i' → ¬ ((i = lo ∧ i' = hi) ∨ (i = hi ∧ i' = lo)) →
      2 * ρg + L < |((u i).2 : ℝ) - (u i').2| := by
    intro i i' hii hna
    have g := grid_sep' D R hR0 hRD lo hi hhi i i' hii hna
    have p1 := abs_le.mp (hpos i); have p2 := abs_le.mp (hpos i')
    have : |grid D R lo i - grid D R lo i'| ≤ |((u i).2 : ℝ) - (u i').2| + 2 * S2 := by
      rw [abs_le]; constructor <;> cases abs_cases (((u i).2 : ℝ) - (u i').2) <;> cases abs_cases
        (grid D R lo i - grid D R lo i') <;> linarith
    linarith
  have hwin : ∀ i, ((0 : ℤ) : ℝ) + ρg ≤ (u i).2 ∧ ((u i).2 : ℝ) ≤ ((0 : ℤ) : ℝ) + (w ^ C : ℕ) - ρg := by
    intro i
    have p := abs_le.mp (hpos i)
    have gn := abs_le.mp (grid_near D R hR0 hRD lo i)
    have hD0 : 0 ≤ D := hR0.trans hRD
    obtain ⟨c1, c2⟩ := idx_range D hD0 i
    simp only [Int.cast_zero, zero_add]; constructor <;> linarith
  have hact : ∀ n ≤ N3, (L : ℝ) + 2 * Real.sqrt Vm < τhi n - τlo n := by
    intro n _
    have : τhi n - τlo n = R + ρ / 8 * ((min n N3 : ℕ) : ℝ) := by
      simp only [hτhi, hτlo]; rw [hgap]; push_cast; ring
    rw [this]; have : 0 ≤ ρ / 8 * ((min n N3 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨Q3, hQlen, hQch, hV, hmot⟩ := amp hS hρ hL hm1 hm2 u v lo hi hlh hvlo hvhi τlo τhi hτ (4 * R) hW K Vm hK
    hVm hV0 0 (fun i => ((u i).2 : ℝ)) ρ0 ρg hg hgsep hwin N3 le_rfl hact
  have hend_lo : τlo N3 = (u lo).2 - ρ * N3 / 16 := by simp only [hτlo, min_self]; ring
  have hend_hi : τhi N3 = (u hi).2 + ρ * N3 / 16 := by simp only [hτhi, min_self]; ring
  refine ⟨Q3, hQlen, hQch, fun i => (hmot i).1, fun i => (hmot i).2, ?_, ?_, fun i => ?_⟩
  · rw [← hend_lo]
    exact Real.abs_le_sqrt (by exact (sq_le_Vfun_lo _ _ _ _ _ _ _).trans hV)
  · rw [← hend_hi]
    exact Real.abs_le_sqrt (by exact (sq_le_Vfun_hi _ _ _ _ _ _ _).trans hV)
  · have h1 := abs_le_of_hd (W := 4 * R) (d := dd (runList Q3 u) (runList Q3 v) i) (by positivity)
    have h2 : |hd (4 * R) (dd (runList Q3 u) (runList Q3 v) i)| ≤ Real.sqrt Vm :=
      Real.abs_le_sqrt (by exact (sq_le_Vfun_h _ _ _ _ _ _ _ i).trans hV)
    simp only [dd] at h1 h2
    linarith

/-- **Steps 3, 4 and 5 of Proposition 1**: from the two settings after the launch to one list on the grid. -/
theorem prop1_back {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {CU : ℝ} (hCU : 0 ≤ CU) (hU : CoalescenceU CU)
    {m : ℕ} (hm2 : 2 * m ≤ w) (u v : Fin m → Rec) (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (hvlo : v lo = u lo) (hvhi : v hi = u hi) (D : ℝ) (R : ℕ) (hRD : (R : ℝ) ≤ D)
    (hgap : (u hi).2 = (u lo).2 + R) (S2 : ℝ)
    (hpos : ∀ i, |((u i).2 : ℝ) - grid D R lo i| ≤ S2) (hcp : ∀ i, |((v i).2 : ℝ) - (u i).2| ≤ 7 + 2 * R)
    (Q0 : List Chunk) (LQ0 : ℕ) (hLQ0 : len Q0 ≤ LQ0) (b : Fin m → Z2) (α e : Fin m → ℤ) (Emax : ℕ)
    (hu : ∀ i, (i ≠ lo ∧ i ≠ hi) → u i = runRec Q0 (b i, α i))
    (hv : ∀ i, (i ≠ lo ∧ i ≠ hi) → v i = runRec Q0 (b i + p3 (e i), α i))
    (he : ∀ i, (i ≠ lo ∧ i ≠ hi) → |e i| ≤ Emax)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) (hβ : HistB u β2)
    (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (K Vm : ℝ) (hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K) (hVm : Vm = (K / ρ) ^ 2 + K)
    (hRV : (L : ℝ) + 2 * Real.sqrt Vm < R) (hR7 : 7 + 2 * (R : ℝ) ≤ 4 * R) (N3 : ℕ)
    (hsep : 2 * (7 + 2 * R + N3 * L / 2) + L + 2 * S2 < D / 2 - R / 2)
    (hw2 : m * D + D / 2 + S2 + (7 + 2 * R + N3 * L / 2) ≤ (w ^ C : ℕ))
    (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (hev : 2 ∣ n1 + n2) (T1 T2 : ℝ) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Gap0 : ℕ) (hG0 : 4 * (R : ℝ) + Real.sqrt Vm ≤ Gap0)
    (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax)
    (hnum : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (CU * (1 + Pmax + Real.sqrt (2 * ((LQ0 + N3 * L : ℕ) + n1 + ((LQ0 + N3 * L : ℕ) + n1 + Emax) +
        Pmax + 2))) / Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2)
    (N5 Nh : ℕ) (hN5 : 0 < N5) (hspeed : 4 * (m * D) ≤ ρ * N5)
    (h5a : (L : ℝ) + 2 * E + 2 * (S2 + 7 + 2 * R + N3 * L / 2 + T1 + T2) < D / 2 - R / 2)
    (h5b : (L : ℝ) + 2 * E + 2 * Real.sqrt Vm + 2 * (T1 + T2) < R + ρ * N3 / 8)
    (h5d : m * D + D / 2 + (S2 + 7 + 2 * R + N3 * L / 2 + T1 + T2) + E ≤ (w ^ C : ℕ))
    (hER : E ≤ R / 10) :
    ∃ (Post : List Chunk) (Y : Fin m → Rec), runList Post u = Y ∧ runList Post v = Y ∧ Bdry D R Y ∧
      HistB Y (((3 / 2) ^ (N3 * L + (n1 + n2)) * (β2 + 1) - 1) / 2 ^ (N5 + Nh) + 2 * (3 / 2) ^ L) ∧
      len Post = N3 * L + (n1 + n2) + (N5 + Nh) * L := by
  have hm1 : 1 ≤ m := by have := hi.2; omega
  have hmw : m ≤ w := by omega
  have hlh : lo ≠ hi := fun h => by have := congrArg Fin.val h; omega
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hD0 : 0 ≤ D := hR0.trans hRD
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hE0 : 0 ≤ E := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    rw [hE]; positivity
  have hsq : 0 ≤ Real.sqrt Vm := Real.sqrt_nonneg _
  -- Step 3
  obtain ⟨Q3, hQ3len, hQ3ch, hmu, hmv, hlo3, hhi3, hcp3⟩ := prop1_amp hS hρ hL hm2 u v lo hi hhi hvlo hvhi D R hRD
    hgap S2 hpos hcp K Vm hK hVm hRV hR7 N3 hsep hw2
  set u3 := runList Q3 u with hu3
  set v3 := runList Q3 v with hv3
  have hlenQ3 : len Q3 = N3 * L := by
    rw [len_const L Q3 (fun ch h => (hQ3ch ch h).1), hQ3len]
  -- Step 4
  have hu' : ∀ i, (i ≠ lo ∧ i ≠ hi) → u3 i = runRec (Q0 ++ Q3) (b i, α i) := by
    intro i hi'; rw [runRec_append, ← hu i hi']; rfl
  have hv' : ∀ i, (i ≠ lo ∧ i ≠ hi) → v3 i = runRec (Q0 ++ Q3) (b i + p3 (e i), α i) := by
    intro i hi'; rw [runRec_append, ← hv i hi']; rfl
  have hgap3 : ∀ i, (i ≠ lo ∧ i ≠ hi) → |(v3 i).2 - (u3 i).2| ≤ Gap0 := by
    intro i _
    have : |(((v3 i).2 - (u3 i).2 : ℤ) : ℝ)| ≤ Gap0 := by push_cast; linarith [hcp3 i]
    exact_mod_cast this
  have hLQ : len (Q0 ++ Q3) ≤ LQ0 + N3 * L := by rw [len_append, hlenQ3]; omega
  obtain ⟨rl, rh, hmerge, hdev⟩ := step4 hCU hU u3 v3 (fun i => i ≠ lo ∧ i ≠ hi) (Q0 ++ Q3) (LQ0 + N3 * L) hLQ
    b α e hu' hv' Emax Gap0 he hgap3 n1 n2 hn1 hn2 (((n1 + n2) / 2 : ℕ) : ℤ) T1 T2 hT1 hT2 hlow Pmax hP hnum
  set s4 : ℤ := (((n1 + n2) / 2 : ℕ) : ℤ)
  set r4 : Z2 := (rl : Z2) + 2 ^ n1 * (rh : Z2)
  set Z : Fin m → Rec := runList [(n1 + n2, s4, r4)] u3 with hZ
  have hZv : runList [(n1 + n2, s4, r4)] v3 = Z := by
    funext i
    show chunkRec (n1 + n2) s4 r4 (v3 i) = chunkRec (n1 + n2) s4 r4 (u3 i)
    by_cases hsp : i ≠ lo ∧ i ≠ hi
    · exact (hmerge i hsp).symm
    · have : v i = u i := by
        by_cases h1 : i = lo
        · rw [h1, hvlo]
        · have h2 : i = hi := by by_contra h2; exact hsp ⟨h1, h2⟩
          rw [h2, hvhi]
      show chunkRec (n1 + n2) s4 r4 (runRec Q3 (v i)) = chunkRec (n1 + n2) s4 r4 (runRec Q3 (u i))
      rw [this]
  have hs4 : (s4 : ℝ) = ((n1 + n2 : ℕ) : ℝ) / 2 := by
    simp only [s4, Int.cast_natCast]; rw [Nat.cast_div hev (by norm_num)]; norm_num
  have hZmove : ∀ i, |((Z i).2 : ℝ) - (u3 i).2| < T1 + T2 := by
    intro i
    have h := hdev (i, false)
    simp only [recOf, Bool.false_eq_true, ite_false] at h
    have : ((Z i).2 : ℝ) = (u3 i).2 + un (n1 + n2) ((u3 i).1 + p3 (u3 i).2 * r4) - s4 := by
      show (((chunkRec (n1 + n2) s4 r4 (u3 i)).2 : ℤ) : ℝ) = _
      simp only [chunkRec]; push_cast; ring
    rw [this, hs4]; push_cast at h ⊢
    have e : ((u3 i).2 : ℝ) + (un (n1 + n2) ((u3 i).1 + p3 (u3 i).2 * r4) : ℝ) - (n1 + n2) / 2 - (u3 i).2 =
      (un (n1 + n2) ((u3 i).1 + p3 (u3 i).2 * r4) : ℝ) - (n1 + n2) / 2 := by ring
    rw [e]; exact h
  set S5 := S2 + 7 + 2 * R + N3 * L / 2 + T1 + T2 with hS5
  have hN3L : (0 : ℝ) ≤ N3 * L / 2 := by positivity
  have hS2 : 0 ≤ S2 := (abs_nonneg _).trans (hpos lo)
  have hS50 : 0 ≤ S5 := by rw [hS5]; linarith
  have hZpos : ∀ i, |((Z i).2 : ℝ) - grid D R lo i| ≤ S5 := by
    intro i
    have a1 := abs_le.mp (hZmove i).le; have a2 := abs_le.mp (hmu i); have a3 := abs_le.mp (hpos i)
    rw [abs_le]; constructor <;> linarith [hS5]
  -- Step 5
  have hZgap : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < (Z j).2 - (Z i).2 := by
    intro i j hij
    by_cases ha : i = lo ∧ j = hi
    · obtain ⟨rfl, rfl⟩ := ha
      have a1 := abs_le.mp (hZmove i).le; have a2 := abs_le.mp (hZmove j).le
      have b1 := abs_le.mp hlo3; have b2 := abs_le.mp hhi3
      have hg : ((u j).2 : ℝ) = (u i).2 + R := by rw [hgap]; push_cast; ring
      linarith
    · have hna : ¬ ((i : ℕ) = lo ∧ (j : ℕ) = lo + 1) := fun ⟨a, c⟩ =>
        ha ⟨Fin.ext a, Fin.ext (by omega)⟩
      have g := grid_sep D R hR0 hRD lo i j hij hna
      have a1 := abs_le.mp (hZpos i); have a2 := abs_le.mp (hZpos j)
      linarith
  have hidx : ∀ i : Fin m, (1 : ℝ) ≤ (i : ℕ) + 1 ∧ ((i : ℕ) : ℝ) + 1 ≤ m := by
    intro i; constructor
    · have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
    · have : (i : ℕ) + 1 ≤ m := i.2; exact_mod_cast this
  set τ : Fin m → ℝ := fun i => ((i : ℕ) + 1) * D with hτ
  have hM : ∀ i, |τ i - (Z i).2| ≤ D := by
    intro i
    have a1 := abs_le.mp (hZpos i); have a2 := abs_le.mp (grid_near D R hR0 hRD lo i)
    rw [abs_le]; simp only [hτ]; constructor <;> linarith
  have hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τ j - τ i := by
    intro i j hij
    have := idx_gap D hD0 i j hij
    simp only [hτ]; linarith [hS50]
  have hwinA : ∀ i, E ≤ (Z i).2 ∧ ((Z i).2 : ℝ) ≤ (w ^ C : ℕ) - E := by
    intro i
    have a1 := abs_le.mp (hZpos i); have a2 := abs_le.mp (grid_near D R hR0 hRD lo i)
    obtain ⟨c1, c2⟩ := idx_range D hD0 i
    constructor <;> linarith
  have hwinB : ∀ i, E ≤ τ i ∧ τ i ≤ (w ^ C : ℕ) - E := by
    intro i
    obtain ⟨c1, c2⟩ := idx_range D hD0 i
    simp only [hτ]; constructor <;> linarith [hS50]
  have hβZ : HistB Z ((3 / 2) ^ (N3 * L + (n1 + n2)) * (β2 + 1) - 1) := by
    have h := histB_run (Q3 ++ [(n1 + n2, s4, r4)]) hβ hβ2
    rw [len_append, hlenQ3] at h
    have hl : len [(n1 + n2, s4, r4)] = n1 + n2 := by simp [len]
    rw [hl] at h
    rw [hZ, hu3, ← runList_append]; exact h
  have hβZ0 : 0 ≤ (3 / 2 : ℝ) ^ (N3 * L + (n1 + n2)) * (β2 + 1) - 1 := by
    have : (1 : ℝ) ≤ (3 / 2) ^ (N3 * L + (n1 + n2)) := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨P5, hP5len, hP5ch, hP5err, hP5h⟩ := phase_coord hS hρ hL hL25 Z hm1 hmw τ N5 Nh hN5 D hD0 hM hspeed
    E δ hδ hE hZgap hgapB hwinA hwinB hβZ0 hβZ
  refine ⟨Q3 ++ (n1 + n2, s4, r4) :: P5, runList P5 Z, ?_, ?_, ?_, hP5h, ?_⟩
  · rw [show Q3 ++ (n1 + n2, s4, r4) :: P5 = Q3 ++ [(n1 + n2, s4, r4)] ++ P5 by simp, runList_append,
      runList_append]
  · rw [show Q3 ++ (n1 + n2, s4, r4) :: P5 = Q3 ++ [(n1 + n2, s4, r4)] ++ P5 by simp, runList_append,
      runList_append, ← hv3, hZv]
  · intro i
    have := hP5err i
    simp only [hτ] at this
    linarith [this, hER]
  · rw [len_append, len_cons, hlenQ3, len_const L P5 (fun ch h => (hP5ch ch h).1), hP5len]
    simp only; ring

end Collatz.Adic

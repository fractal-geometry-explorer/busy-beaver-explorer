import CollatzLHard.Prop1Tools

/-!
# Proposition 1, Steps 1 and 2

From a list at an instruction boundary (label `i` within `R/10` of `(i+1)D`), Step 1 moves the exponents to the grid
(spectators at their positions, the active pair `lo, lo+1` at gap `R` around their midpoint), and Step 2 normalizes,
switches and launches the active pair.
-/

namespace Collatz.Adic

open Finset

/-- The boundary condition of an instruction. -/
def Bdry {m : ℕ} (D R : ℝ) (x : Fin m → Rec) : Prop := ∀ i : Fin m, |((x i).2 : ℝ) - ((i : ℕ) + 1) * D| ≤ R / 10

theorem bdry_gap {m : ℕ} {D R : ℝ} (hD : 0 ≤ D) {x : Fin m → Rec} (h : Bdry D R x) (i j : Fin m) (hij : i < j) :
    D - R / 5 ≤ ((x j).2 : ℝ) - (x i).2 := by
  have hi := abs_le.mp (h i); have hj := abs_le.mp (h j)
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
  have : D ≤ ((j : ℕ) : ℝ) * D - (i : ℕ) * D := by nlinarith
  nlinarith

/-- **Steps 1 and 2 of Proposition 1.** -/
theorem prop1_front {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {m : ℕ} (hmw : m ≤ w) (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (D : ℝ) (R : ℕ) (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (hRD : (R : ℝ) ≤ D) (hRL : (L : ℝ) + 2 * E < R) (hDL : (L : ℝ) + 2 * E < D / 2 - R / 2)
    (hwin2 : (m + 1) * D + E + R ≤ (w ^ C : ℕ))
    (N1 : ℕ) (hN1 : 0 < N1) (hspeed : 4 * (m * D) ≤ ρ * N1)
    (dmax Bc Λ2 : ℕ) (hdmax : (R : ℝ) + 2 * E ≤ dmax)
    {β0 : ℝ} (hβ0 : 0 ≤ β0) (hBc : (β0 + 2 * (3 / 2) ^ L) * (1 + 3 ^ dmax) ≤ Bc)
    (hΛ2 : 200 * (1 + dmax + Nat.log 2 (2 + Bc)) ^ 2 ≤ Λ2)
    (x : Fin m → Rec) (hx : Bdry D R x) (hβ : HistB x β0) :
    ∃ (P1 P2 : List Chunk) (r0 : Z2) (a : ℤ) (Pl : List Chunk),
      P1.length = N1 ∧ (∀ ch ∈ P1, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      len P2 ≤ Λ2 ∧ ssum P2 = 0 ∧ len Pl ≤ 2 * R ∧ ssum Pl = 0 ∧
      (runList (P1 ++ P2) x lo).2 = a ∧
      (∀ i, |((runList (P1 ++ P2) x i).2 : ℝ) - grid D R lo i| ≤ E + Λ2) ∧
      HistB (runList (P1 ++ P2) x) ((3 / 2) ^ Λ2 * (β0 + 2 * (3 / 2) ^ L + 1)) ∧
      runList ((7, 3, r0) :: Pl) (runList (P1 ++ P2) x) lo =
        runList ((7, 3, r0 + p3 (-a)) :: Pl) (runList (P1 ++ P2) x) hi ∧
      runList ((7, 3, r0) :: Pl) (runList (P1 ++ P2) x) hi =
        runList ((7, 3, r0 + p3 (-a)) :: Pl) (runList (P1 ++ P2) x) lo ∧
      (runList ((7, 3, r0) :: Pl) (runList (P1 ++ P2) x) hi).2 =
        (runList ((7, 3, r0) :: Pl) (runList (P1 ++ P2) x) lo).2 + R := by
  have hm1 : 1 ≤ m := by have := hi.2; omega
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hD0 : 0 ≤ D := hR0.trans hRD
  have hE0 : 0 ≤ E := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    rw [hE]; positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set τ : Fin m → ℝ := fun i => grid D R lo i with hτ
  have hτnear : ∀ i, |τ i - ((i : ℕ) + 1) * D| ≤ D / 2 := fun i => grid_near D R hR0 hRD lo i
  -- Step 1
  have hM : ∀ i, |τ i - (x i).2| ≤ D := by
    intro i
    have a1 := abs_le.mp (hτnear i); have a2 := abs_le.mp (hx i)
    rw [abs_le]; constructor <;> linarith
  have hgapA : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < (x j).2 - (x i).2 := by
    intro i j hij; have := bdry_gap hD0 hx i j hij; linarith
  have hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τ j - τ i := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    by_cases ha : (i : ℕ) = lo ∧ (j : ℕ) = lo + 1
    · simp only [hτ]; rw [ha.1, ha.2, grid_act]; exact hRL
    · have := grid_sep D R hR0 hRD lo i j hij' ha; simp only [hτ]; linarith
  have hidx : ∀ i : Fin m, (1 : ℝ) ≤ (i : ℕ) + 1 ∧ ((i : ℕ) : ℝ) + 1 ≤ m := by
    intro i; constructor
    · have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
    · have : (i : ℕ) + 1 ≤ m := i.2; exact_mod_cast this
  have hwinA : ∀ i, E ≤ (x i).2 ∧ ((x i).2 : ℝ) ≤ (w ^ C : ℕ) - E := by
    intro i
    have a2 := abs_le.mp (hx i); obtain ⟨b1, b2⟩ := hidx i
    have c1 : D ≤ ((i : ℕ) + 1) * D := by nlinarith
    have c2 : ((i : ℕ) + 1) * D ≤ m * D := by nlinarith
    constructor <;> nlinarith
  have hwinB : ∀ i, E ≤ τ i ∧ τ i ≤ (w ^ C : ℕ) - E := by
    intro i
    have a2 := abs_le.mp (hτnear i); obtain ⟨b1, b2⟩ := hidx i
    have c1 : D ≤ ((i : ℕ) + 1) * D := by nlinarith
    have c2 : ((i : ℕ) + 1) * D ≤ m * D := by nlinarith
    constructor <;> nlinarith
  obtain ⟨P1, hP1len, hP1ch, hP1err, hP1h⟩ := phase_coord hS hρ hL hL25 x hm1 hmw τ N1 0 hN1 D hD0 hM hspeed
    E δ hδ hE hgapA hgapB hwinA hwinB hβ0 hβ
  set x1 := runList P1 x with hx1
  -- Step 2
  set β1 := β0 / 2 ^ (N1 + 0) + 2 * (3 / 2) ^ L
  have hβ1 : 0 ≤ β1 := by positivity
  have hβ1le : β1 ≤ β0 + 2 * (3 / 2) ^ L := by
    have : β0 / 2 ^ (N1 + 0) ≤ β0 := div_le_self hβ0 (one_le_pow₀ (by norm_num))
    linarith
  have hdiff : (R : ℝ) - 2 * E ≤ (x1 hi).2 - (x1 lo).2 ∧ ((x1 hi).2 : ℝ) - (x1 lo).2 ≤ R + 2 * E := by
    have e1 := abs_le.mp (hP1err lo); have e2 := abs_le.mp (hP1err hi)
    have g : τ hi - τ lo = R := by simp only [hτ]; rw [hhi, grid_act]
    constructor <;> linarith
  set d := ((x1 hi).2 - (x1 lo).2).toNat with hd
  have hdpos : (0 : ℤ) < (x1 hi).2 - (x1 lo).2 := by
    have : (0 : ℝ) < ((x1 hi).2 : ℝ) - (x1 lo).2 := by linarith [hdiff.1]
    exact_mod_cast this
  have hdeq : (x1 hi).2 = (x1 lo).2 + d := by rw [hd, Int.toNat_of_nonneg hdpos.le]; ring
  have hd0 : 0 < d := by omega
  have hdle : d ≤ dmax := by
    have : ((d : ℤ) : ℝ) ≤ dmax := by
      rw [hd, Int.toNat_of_nonneg hdpos.le]; push_cast; linarith [hdiff.2]
    exact_mod_cast this
  obtain ⟨c, P2, r0, a, Pl, hc, hP2len, hlen2, hs2, hPllen, hlenl, hsl, ha_lo, ha_hi, e1, e2, e3⟩ :=
    step2 x1 lo hi d hd0 hdeq hP1h R
  -- the size of the integer displacement
  have hcB : c.natAbs ≤ Bc := by
    have h3 : (3 : ℝ) ^ d ≤ 3 ^ dmax := pow_le_pow_right₀ (by norm_num) hdle
    have : (c.natAbs : ℝ) ≤ Bc := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      refine hc.trans ?_
      refine le_trans ?_ hBc
      have : β1 + 3 ^ d * β1 ≤ β1 * (1 + 3 ^ dmax) := by nlinarith
      refine this.trans ?_
      gcongr
    exact_mod_cast this
  have hP2Λ : len P2 ≤ Λ2 := by
    rw [hlen2]; refine hP2len.trans (le_trans ?_ hΛ2)
    have : Nat.log 2 (2 + c.natAbs) ≤ Nat.log 2 (2 + Bc) := Nat.log_mono_right (by omega)
    have : 1 + d + Nat.log 2 (2 + c.natAbs) ≤ 1 + dmax + Nat.log 2 (2 + Bc) := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have hx2 : runList (P1 ++ P2) x = runList P2 x1 := by rw [runList_append]
  refine ⟨P1, P2, r0, a, Pl, by simpa using hP1len, hP1ch, hP2Λ, hs2, by omega, hsl, by rw [hx2]; exact ha_lo,
    fun i => ?_, ?_, by rw [hx2]; exact e1, by rw [hx2]; exact e2, by rw [hx2]; exact e3⟩
  · rw [hx2, runList_apply]
    have u := unit_expo P2 hs2 (x1 i)
    have e := abs_le.mp (hP1err i)
    have hl : ((len P2 : ℕ) : ℝ) ≤ Λ2 := by exact_mod_cast hP2Λ
    have u1 : (((x1 i).2 : ℤ) : ℝ) ≤ ((runRec P2 (x1 i)).2 : ℝ) := by exact_mod_cast u.1
    have u2 : (((runRec P2 (x1 i)).2 : ℤ) : ℝ) ≤ (x1 i).2 + len P2 := by exact_mod_cast u.2
    rw [abs_le]; simp only [hτ] at e; simp only [hx1, runList_apply] at u1 u2 e ⊢
    constructor <;> linarith
  · rw [hx2]
    have hh := histB_run P2 hP1h hβ1
    refine histB_mono hh ?_
    have h32 : (3 / 2 : ℝ) ^ len P2 ≤ (3 / 2) ^ Λ2 := pow_le_pow_right₀ (by norm_num) hP2Λ
    have : (3 / 2 : ℝ) ^ len P2 * (β1 + 1) ≤ (3 / 2) ^ Λ2 * (β0 + 2 * (3 / 2) ^ L + 1) := by
      gcongr
    linarith

end Collatz.Adic

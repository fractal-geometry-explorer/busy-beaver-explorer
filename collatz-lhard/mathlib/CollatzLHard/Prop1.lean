import CollatzLHard.Swap

/-!
# Tools for assembling Proposition 1

* `phase_coord`: a phase (path tracking along a linear path, then a hold) stated coordinatewise, starting from the
  actual exponents.
* `switch_shift`: the residue `r + 3^(−a)` acting on `(b, α)` equals the residue `r` acting on `(b + 3^(α−a), α)`.
* the grid `γ` of Step 1 and its separation.
-/

namespace Collatz.Adic

open Finset

theorem norm_le_of_coord {m : ℕ} (v : Vec m) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |v i| ≤ M) : ‖v‖ ≤ m * M := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin m, M ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have hm : (1 : ℝ) ≤ m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (by exact_mod_cast h0)
  rcases hm with hm | hm
  · rw [Real.sqrt_le_left (by positivity)]
    refine hs.trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_nonneg M]
  · subst hm; simp

/-- The vector with coordinates `f`. -/
noncomputable def vec {m : ℕ} (f : Fin m → ℝ) : Vec m := (WithLp.equiv 2 _).symm f

@[simp] theorem vec_apply {m : ℕ} (f : Fin m → ℝ) (i : Fin m) : vec f i = f i := rfl

@[simp] theorem expo_apply {m : ℕ} (x : Fin m → Rec) (i : Fin m) : expo x i = ((x i).2 : ℝ) := rfl

/-- **A phase, coordinatewise**: from the actual exponents to targets `τ`, in `N` tracking chunks and `Nh` holding
chunks. -/
theorem phase_coord {L : ℕ} {ρ : ℝ} {w C : ℕ} (hS : Steering L ρ w C) (hρ : 0 < ρ) (hL : Even L) (hL25 : 25 ≤ L)
    {m : ℕ} (x0 : Fin m → Rec) (hm1 : 1 ≤ m) (hm : m ≤ w) (τ : Fin m → ℝ) (N Nh : ℕ) (hN : 0 < N)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i, |τ i - (x0 i).2| ≤ M) (hspeed : 4 * (m * M) ≤ ρ * N)
    (E δ : ℝ) (hδ : m * L / 10 + ρ / 4 ≤ δ) (hE : E = δ ^ 2 / ρ + δ)
    (hgapA : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < (x0 j).2 - (x0 i).2)
    (hgapB : ∀ i j : Fin m, i < j → (L : ℝ) + 2 * E < τ j - τ i)
    (hwinA : ∀ i, E ≤ (x0 i).2 ∧ ((x0 i).2 : ℝ) ≤ (w ^ C : ℕ) - E)
    (hwinB : ∀ i, E ≤ τ i ∧ τ i ≤ (w ^ C : ℕ) - E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : HistB x0 β) :
    ∃ P : List Chunk, P.length = N + Nh ∧ (∀ ch ∈ P, ch.1 = L ∧ ch.2.1 = ((L / 2 : ℕ) : ℤ)) ∧
      (∀ i, |((runList P x0 i).2 : ℝ) - τ i| ≤ E) ∧
      HistB (runList P x0) (β / 2 ^ (N + Nh) + 2 * (3 / 2) ^ L) := by
  have hE0 : 0 ≤ E := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    rw [hE]; positivity
  have hspeed' : 4 * ‖vec τ - expo x0‖ ≤ ρ * N := by
    refine le_trans ?_ hspeed
    have := norm_le_of_coord (vec τ - expo x0) M hM0 (fun i => by simpa using hM i)
    linarith
  obtain ⟨P, hlen, hch, herr, hh⟩ := phase hS hρ hL hL25 x0 hm1 hm (expo x0) (vec τ) N Nh hN hspeed' E δ hδ hE
    (by simpa using hE0) (fun i j hij => by simpa using hgapA i j hij) (fun i j hij => by simpa using hgapB i j hij)
    (fun i => by simpa using hwinA i) (fun i => by simpa using hwinB i) hβ0 hβ
  refine ⟨P, hlen, hch, fun i => ?_, hh⟩
  have := coord_le_norm (expo (runList P x0) - vec τ) i
  simpa using this.trans herr

/-- **The switch residue as an offset shift.** -/
theorem switch_shift (k : ℕ) (s : ℤ) (r : Z2) (b : Z2) (α a : ℤ) :
    chunkRec k s (r + p3 (-a)) (b, α) = chunkRec k s r (b + p3 (α - a), α) := by
  simp only [chunkRec]
  have : b + p3 α * (r + p3 (-a)) = b + p3 (α - a) + p3 α * r := by
    rw [mul_add, ← p3_add, sub_eq_add_neg]; ring
  rw [this]

theorem runList_comp {m : ℕ} (P : List Chunk) (v : Fin m → Rec) (σ : Fin m → Fin m) :
    runList P (v ∘ σ) = runList P v ∘ σ := rfl

/-- Unit programs with `s = 0` raise each exponent by at most their length. -/
theorem unit_expo (P : List Chunk) (hs : ssum P = 0) (x : Rec) :
    x.2 ≤ (runRec P x).2 ∧ (runRec P x).2 ≤ x.2 + len P := by
  have := runRec_expo P x; rw [hs] at this; constructor <;> linarith [this.1, this.2]

/-! ## The grid of Step 1 -/

/-- Grid positions: label `i` at `(i+1)D`, except that the active pair `lo, lo+1` sits at gap `R` around the
midpoint of their two positions. -/
noncomputable def grid (D R : ℝ) (lo i : ℕ) : ℝ :=
  if i = lo then (i + 1) * D + D / 2 - R / 2 else if i = lo + 1 then (i + 1) * D - D / 2 + R / 2 else (i + 1) * D

theorem grid_act (D R : ℝ) (lo : ℕ) : grid D R lo (lo + 1) - grid D R lo lo = R := by
  simp only [grid, show lo + 1 ≠ lo by omega, ite_false, ite_true]; push_cast; ring

theorem grid_near (D R : ℝ) (hR : 0 ≤ R) (hRD : R ≤ D) (lo i : ℕ) : |grid D R lo i - (i + 1) * D| ≤ D / 2 := by
  unfold grid; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem grid_sep (D R : ℝ) (hR : 0 ≤ R) (hRD : R ≤ D) (lo i j : ℕ) (hij : i < j) (hna : ¬ (i = lo ∧ j = lo + 1)) :
    D / 2 - R / 2 ≤ grid D R lo j - grid D R lo i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hD : 0 ≤ D := hR.trans hRD
  have hk : (0 : ℝ) ≤ k * D := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [add_zero] at hna ⊢
    unfold grid
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | omega | (push_cast; nlinarith)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hkD : D ≤ k * D := by nlinarith
    unfold grid
    split_ifs <;> push_cast <;> nlinarith

theorem idx_gap (D : ℝ) (hD : 0 ≤ D) (i j : ℕ) (h : i < j) : D ≤ ((j : ℝ) + 1) * D - ((i : ℝ) + 1) * D := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  nlinarith

theorem idx_range (D : ℝ) (hD : 0 ≤ D) {m : ℕ} (i : Fin m) :
    D ≤ (((i : ℕ) : ℝ) + 1) * D ∧ (((i : ℕ) : ℝ) + 1) * D ≤ m * D := by
  have b1 : (1 : ℝ) ≤ (i : ℕ) + 1 := by have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
  have b2 : ((i : ℕ) : ℝ) + 1 ≤ m := by have : (i : ℕ) + 1 ≤ m := i.2; exact_mod_cast this
  constructor <;> nlinarith

end Collatz.Adic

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

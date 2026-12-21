import CollatzLHard.Merge

/-!
# Step 4 of Proposition 1: merge the spectator copies with one common block

One chunk of `n₁ + n₂` steps, residue `r = r₁ + 2^(n₁) r₂`.  A residue is bad if

* some record's odd count over the first `n₁` steps deviates from `n₁/2` by `T₁` or more, or
* some record's odd count over the last `n₂` steps deviates from `n₂/2` by `T₂` or more, or
* the first part is good, but some spectator's two copies do not merge in the last `n₂` steps.

The first two are Hoeffding (`count_dev`).  For the third, at the cut the copies are related by `Y = 3^p X + z` with
`z ∈ ℤ` (`copies`), `p ≤ P_max` and `log(2 + |z|)` bounded (`nomerge_bound`), and the unequal-exponent estimate of
Appendix A bounds the non-merging continuations.  `step4`: if the union bound is below one, a good residue exists:
every spectator's copies merge, and every record's centred exponent changes by less than `T₁ + T₂`.
-/

namespace Collatz.Adic

open Finset Classical

/-- The odd count of `x` over an `n`-chunk with residue `r` deviates from `n/2` by at least `T`. -/
def Dev (n : ℕ) (T : ℝ) (x : Rec) (r : Z2) : Prop :=
  (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * r) ∨ (un n (x.1 + p3 x.2 * r) : ℝ) ≤ n / 2 - T

theorem count_dev (n : ℕ) (hn : 0 < n) (T : ℝ) (hT : 0 ≤ T) (x : Rec) :
    ((univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2))).card : ℝ) ≤
      2 * 2 ^ n * Real.exp (-2 * T ^ 2 / n) := by
  have hsub : univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2)) ⊆
      univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ))) ∪
      univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T) := by
    intro r hr
    rw [mem_filter] at hr
    rw [mem_union, mem_filter, mem_filter]
    rcases hr.2 with h | h
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ))))
    (univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T))
  have h3 := count_hi n x.1 x.2 hn T hT
  have h4 := count_lo n x.1 x.2 hn T hT
  have : ((univ.filter (fun r : Fin (2 ^ n) => Dev n T x ((r : ℕ) : Z2))).card : ℝ) ≤
      (univ.filter (fun r : Fin (2 ^ n) => (n : ℝ) / 2 + T ≤ un n (x.1 + p3 x.2 * (r : ℕ)))).card +
      (univ.filter (fun r : Fin (2 ^ n) => (un n (x.1 + p3 x.2 * (r : ℕ)) : ℝ) ≤ n / 2 - T)).card := by
    exact_mod_cast h1.trans h2
  linarith

theorem log_two_add_le (z : ℤ) (N : ℕ) (hz : |(z : ℝ)| ≤ 3 * 3 ^ N) :
    Real.log (2 + |(z : ℝ)|) ≤ 2 * (N + 2) := by
  have h3 : (1 : ℝ) ≤ 3 ^ N := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 2 + |(z : ℝ)| := by positivity
  have hle : 2 + |(z : ℝ)| ≤ 3 ^ (N + 2) := by rw [pow_add]; nlinarith
  calc Real.log (2 + |(z : ℝ)|) ≤ Real.log (3 ^ (N + 2)) := Real.log_le_log hpos hle
    _ = (N + 2) * Real.log 3 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (N + 2) * 2 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    _ = 2 * (N + 2) := by ring

/-- **The non-merging continuations** at a good cut, from the integer displacement and Appendix A. -/
theorem nomerge_bound {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) (P : List Chunk) (w0 δ : Z2) (α : ℤ) (p : ℕ)
    (n2 : ℕ) (hn2 : 0 < n2) (s : ℤ)
    (hp : (runRec P (w0 + δ, α)).2 = (runRec P (w0, α)).2 + p) (D : ℤ)
    (hD : (3 : Z2) ^ un (len P) ((w0 + δ) + p3 α * pack P 0) * δ = D)
    (Dexp : ℕ) (hDb : |D| ≤ 3 ^ Dexp) (Pmax : ℕ) (hpP : p ≤ Pmax) :
    ((univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (w0, α)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (w0 + δ, α)))).card : ℝ) ≤
      C * (1 + Pmax + Real.sqrt (2 * (len P + Dexp + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
  obtain ⟨z, hz, hzb⟩ := copies P w0 δ α p hp D hD
  set X := runRec P (w0, α)
  have hY : runRec P (w0 + δ, α) = (3 ^ p * X.1 + z, X.2 + p) := Prod.ext hz hp
  rw [hY]
  have hc := count_nomerge X p z n2 s
  have hu := hU n2 p z hn2
  -- the size of `z`
  set N := len P + Dexp + Pmax
  have hz3 : |(z : ℝ)| ≤ 3 * 3 ^ N := by
    have h1 : (1 : ℤ) ≤ 2 ^ len P := one_le_pow₀ (by norm_num)
    have h2 : |z| ≤ 2 ^ len P * |z| := le_mul_of_one_le_left (abs_nonneg z) h1
    have a1 : (3 : ℤ) ^ Dexp ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : (3 : ℤ) ^ len P ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have a3 : (3 : ℤ) ^ (p + len P) ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have : |z| ≤ 3 * 3 ^ N := by linarith
    have : ((|z| : ℤ) : ℝ) ≤ ((3 * 3 ^ N : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hlog := log_two_add_le z N hz3
  have hmono : C * (1 + p + Real.sqrt (Real.log (2 + |(z : ℝ)|))) / Real.sqrt n2 * 2 ^ n2 ≤
      C * (1 + Pmax + Real.sqrt (2 * (len P + Dexp + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
    have hs : Real.sqrt (Real.log (2 + |(z : ℝ)|)) ≤ Real.sqrt (2 * (len P + Dexp + Pmax + 2)) := by
      apply Real.sqrt_le_sqrt; simpa [N] using hlog
    have hp' : (p : ℝ) ≤ Pmax := by exact_mod_cast hpP
    gcongr
  calc _ ≤ ((univ.filter (fun h : Fin (2 ^ n2) => ¬ MeetU n2 p z h)).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := hu
    _ ≤ _ := hmono

/-! ## The counting argument -/

theorem one_le_sum_ite {γ : Type*} [Fintype γ] (q : γ → Prop) [DecidablePred q] (h : ∃ a, q a) :
    (1 : ℝ) ≤ ∑ a, (if q a then (1 : ℝ) else 0) := by
  obtain ⟨a, ha⟩ := h
  have := single_le_sum (f := fun a => if q a then (1 : ℝ) else 0) (fun a _ => by split_ifs <;> norm_num)
    (mem_univ a)
  simpa [ha] using this

/-- **The union bound** over pairs `(x, y)`: low deviations, high deviations, and non-merging after a good low
part. -/
theorem exists_good_pair {α β κ ι : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
    (d1 : κ → α → Prop) (d2 : κ → α → β → Prop) (sp : ι → Prop) (nm : ι → α → β → Prop)
    (a1 a2 a3 : ℝ)
    (h1 : ∀ k, ((univ.filter (d1 k)).card : ℝ) ≤ a1)
    (h2 : ∀ k x, ((univ.filter (d2 k x)).card : ℝ) ≤ a2)
    (h3 : ∀ i x, sp i → (∀ k, ¬ d1 k x) → ((univ.filter (nm i x)).card : ℝ) ≤ a3)
    (ha3 : 0 ≤ a3)
    (hnum : (Fintype.card κ : ℝ) * a1 * Fintype.card β + Fintype.card α * (Fintype.card κ * a2) +
      Fintype.card α * (Fintype.card ι * a3) < Fintype.card α * Fintype.card β) :
    ∃ x y, (∀ k, ¬ d1 k x) ∧ (∀ k, ¬ d2 k x y) ∧ ∀ i, sp i → ¬ nm i x y := by
  by_contra hno
  push Not at hno
  set I1 : α → ℝ := fun x => ∑ k, (if d1 k x then (1 : ℝ) else 0)
  set I2 : α → β → ℝ := fun x y => ∑ k, (if d2 k x y then (1 : ℝ) else 0)
  set I3 : α → β → ℝ := fun x y => ∑ i, (if sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y then (1 : ℝ) else 0)
  have hpt : ∀ x y, (1 : ℝ) ≤ I1 x + I2 x y + I3 x y := by
    intro x y
    have n1 : 0 ≤ I1 x := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have n2 : 0 ≤ I2 x y := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have n3 : 0 ≤ I3 x y := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases g1 : ∀ k, ¬ d1 k x
    · by_cases g2 : ∀ k, ¬ d2 k x y
      · obtain ⟨i, hi, hnm⟩ := hno x y g1 g2
        have : 1 ≤ I3 x y := by
          simp only [I3]; exact one_le_sum_ite (fun i => sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y) ⟨i, hi, g1, hnm⟩
        linarith
      · push Not at g2
        have : 1 ≤ I2 x y := one_le_sum_ite _ g2; linarith
    · push Not at g1
      have : 1 ≤ I1 x := one_le_sum_ite _ g1; linarith
  have htot : (Fintype.card α : ℝ) * Fintype.card β ≤ ∑ x, ∑ y, (I1 x + I2 x y + I3 x y) := by
    have : (Fintype.card α : ℝ) * Fintype.card β = ∑ _x : α, ∑ _y : β, (1 : ℝ) := by simp
    rw [this]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
  have s1 : ∑ x : α, ∑ _y : β, I1 x ≤ Fintype.card κ * a1 * Fintype.card β := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    have : ∑ x : α, I1 x ≤ Fintype.card κ * a1 := by
      simp only [I1]; rw [sum_comm]
      calc ∑ k : κ, ∑ x : α, (if d1 k x then (1 : ℝ) else 0) ≤ ∑ _k : κ, a1 :=
            sum_le_sum fun k _ => by rw [sum_boole]; exact h1 k
        _ = Fintype.card κ * a1 := by simp
    have hb : (0 : ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
    nlinarith
  have s2 : ∑ x : α, ∑ y : β, I2 x y ≤ Fintype.card α * (Fintype.card κ * a2) := by
    calc ∑ x : α, ∑ y : β, I2 x y ≤ ∑ _x : α, (Fintype.card κ * a2) := by
          refine sum_le_sum fun x _ => ?_
          simp only [I2]; rw [sum_comm]
          calc ∑ k : κ, ∑ y : β, (if d2 k x y then (1 : ℝ) else 0) ≤ ∑ _k : κ, a2 :=
                sum_le_sum fun k _ => by rw [sum_boole]; exact h2 k x
            _ = Fintype.card κ * a2 := by simp
      _ = Fintype.card α * (Fintype.card κ * a2) := by simp
  have s3 : ∑ x : α, ∑ y : β, I3 x y ≤ Fintype.card α * (Fintype.card ι * a3) := by
    calc ∑ x : α, ∑ y : β, I3 x y ≤ ∑ _x : α, (Fintype.card ι * a3) := by
          refine sum_le_sum fun x _ => ?_
          simp only [I3]; rw [sum_comm]
          calc ∑ i : ι, ∑ y : β, (if sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y then (1 : ℝ) else 0)
              ≤ ∑ _i : ι, a3 := by
                refine sum_le_sum fun i _ => ?_
                rw [sum_boole]
                by_cases hc : sp i ∧ ∀ k, ¬ d1 k x
                · refine le_trans ?_ (h3 i x hc.1 hc.2)
                  exact_mod_cast card_le_card (fun y hy => by
                    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2.2)
                · have : (univ.filter (fun y => sp i ∧ (∀ k, ¬ d1 k x) ∧ nm i x y)) = ∅ := by
                    ext y; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
                    intro h; exact hc ⟨h.1, h.2.1⟩
                  rw [this]; simpa using ha3
            _ = Fintype.card ι * a3 := by simp
      _ = Fintype.card α * (Fintype.card ι * a3) := by simp
  have hsplit : ∑ x : α, ∑ y : β, (I1 x + I2 x y + I3 x y) =
      ∑ x : α, ∑ _y : β, I1 x + ∑ x : α, ∑ y : β, I2 x y + ∑ x : α, ∑ y : β, I3 x y := by
    simp only [sum_add_distrib]
  linarith

/-- The records of both lists. -/
noncomputable def recOf {m : ℕ} (u v : Fin m → Rec) (k : Fin m × Bool) : Rec := if k.2 then v k.1 else u k.1

/-- The non-merging continuations of one spectator at a good cut. -/
theorem spect_bound {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) {m : ℕ} (u v : Fin m → Rec)
    (Q : List Chunk) (bi : Z2) (αi ei : ℤ) (i : Fin m)
    (hu : u i = runRec Q (bi, αi)) (hv : v i = runRec Q (bi + p3 ei, αi))
    (Emax Gap0 : ℕ) (he : |ei| ≤ Emax) (hgap : |(v i).2 - (u i).2| ≤ Gap0)
    (n1 n2 : ℕ) (hn2 : 0 < n2) (s : ℤ) (T1 : ℝ)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax) (rl : Z2)
    (gu : ¬ Dev n1 T1 (u i) rl) (gv : ¬ Dev n1 T1 (v i) rl) :
    ((univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (chunkRec n1 0 rl (u i)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (chunkRec n1 0 rl (v i)))).card : ℝ) ≤
      C * (1 + Pmax + Real.sqrt (2 * (len Q + n1 + (len Q + n1 + Emax) + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2 := by
  set P := Q ++ [(n1, (0 : ℤ), rl)]
  have hXu : chunkRec n1 0 rl (u i) = runRec P (bi, αi) := by rw [runRec_append, ← hu]; rfl
  have hXv : chunkRec n1 0 rl (v i) = runRec P (bi + p3 ei, αi) := by rw [runRec_append, ← hv]; rfl
  have hlenP : len P = len Q + n1 := by simp [P, len]
  have hssP : ssum P = ssum Q := by simp [P, ssum]
  simp only [Dev, not_or, not_le] at gu gv
  set uu := un n1 ((u i).1 + p3 (u i).2 * rl)
  set uv := un n1 ((v i).1 + p3 (v i).2 * rl)
  have hX1u2 : (chunkRec n1 0 rl (u i)).2 = (u i).2 + uu := by simp only [chunkRec, sub_zero, uu]
  have hX1v2 : (chunkRec n1 0 rl (v i)).2 = (v i).2 + uv := by simp only [chunkRec, sub_zero, uv]
  have hgr : |((v i).2 : ℝ) - (u i).2| ≤ Gap0 := by exact_mod_cast hgap
  have hlowu : (Emax : ℝ) < uu := by linarith [gu.1]
  have hlowv : (Emax : ℝ) < uv := by linarith [gv.1]
  have hDexp : ∀ (uY : ℕ) (σ : ℤ), uY ≤ len P → (Emax : ℤ) < uY → (σ = 1 ∨ σ = -1) →
      ∃ D : ℤ, (3 : Z2) ^ uY * (σ * p3 ei) = D ∧ |D| ≤ 3 ^ (len Q + n1 + Emax) := by
    intro uY σ huY hEu hσ
    have hnn : 0 ≤ (uY : ℤ) + ei := by have := (abs_le.mp he).1; omega
    refine ⟨σ * 3 ^ ((uY : ℤ) + ei).toNat, ?_, ?_⟩
    · have : (3 : Z2) ^ uY * p3 ei = 3 ^ ((uY : ℤ) + ei).toNat := by
        rw [← p3_nat, ← p3_nat, ← p3_add, Int.toNat_of_nonneg hnn]
      push_cast; rw [← this]; ring
    · have hb : ((uY : ℤ) + ei).toNat ≤ len Q + n1 + Emax := by
        have := (abs_le.mp he).2; rw [← hlenP]; omega
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg, abs_pow] <;>
        exact (pow_le_pow_right₀ (by norm_num) hb).trans_eq' (by norm_num)
  have hpbound : ∀ d : ℤ, d = (chunkRec n1 0 rl (v i)).2 - (chunkRec n1 0 rl (u i)).2 → |d| ≤ Pmax := by
    intro d hd
    have : |(d : ℝ)| ≤ Pmax := by
      rw [hd, hX1u2, hX1v2]; push_cast
      have := abs_le.mp hgr; rw [abs_le]; constructor <;> linarith [gu.1, gu.2, gv.1, gv.2]
    exact_mod_cast this
  rcases le_total (chunkRec n1 0 rl (u i)).2 (chunkRec n1 0 rl (v i)).2 with hle | hle
  · set p := ((chunkRec n1 0 rl (v i)).2 - (chunkRec n1 0 rl (u i)).2).toNat
    have hp : (runRec P (bi + p3 ei, αi)).2 = (runRec P (bi, αi)).2 + p := by
      rw [← hXu, ← hXv]; simp only [p]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hpP : p ≤ Pmax := by
      have := hpbound _ rfl; simp only [p]; rw [abs_le] at this; omega
    have huY : (un (len P) ((bi + p3 ei, αi).1 + p3 (bi + p3 ei, αi).2 * pack P 0) : ℤ) =
        (runRec P (bi + p3 ei, αi)).2 - αi + ssum P := run_un P (bi + p3 ei, αi) 0
    have hEu : (Emax : ℤ) < un (len P) ((bi + p3 ei, αi).1 + p3 (bi + p3 ei, αi).2 * pack P 0) := by
      rw [huY, ← hXv, hX1v2, hssP]
      have hexpv := (runRec_expo Q (bi + p3 ei, αi)).1
      rw [← hv] at hexpv
      have : (Emax : ℤ) < uv := by exact_mod_cast hlowv
      simp only at hexpv; omega
    obtain ⟨D, hD, hDb⟩ := hDexp _ 1 (un_le _ _) hEu (Or.inl rfl)
    simp only [Int.cast_one, one_mul] at hD
    have := nomerge_bound hC hU P bi (p3 ei) αi p n2 hn2 s hp D hD _ hDb Pmax hpP
    rw [hXu, hXv]
    refine this.trans (le_of_eq ?_)
    rw [hlenP]; push_cast; ring
  · set p := ((chunkRec n1 0 rl (u i)).2 - (chunkRec n1 0 rl (v i)).2).toNat
    have e0 : bi + p3 ei + -p3 ei = bi := by ring
    have hp : (runRec P (bi + p3 ei + -p3 ei, αi)).2 = (runRec P (bi + p3 ei, αi)).2 + p := by
      rw [e0, ← hXu, ← hXv]; simp only [p]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hpP : p ≤ Pmax := by
      have := hpbound _ rfl; simp only [p]; rw [abs_le] at this; omega
    have huY : (un (len P) ((bi + p3 ei + -p3 ei, αi).1 + p3 (bi + p3 ei + -p3 ei, αi).2 * pack P 0) : ℤ) =
        (runRec P (bi + p3 ei + -p3 ei, αi)).2 - αi + ssum P := run_un P (bi + p3 ei + -p3 ei, αi) 0
    have hEu : (Emax : ℤ) < un (len P) ((bi + p3 ei + -p3 ei, αi).1 + p3 (bi + p3 ei + -p3 ei, αi).2 * pack P 0) := by
      rw [huY, e0, ← hXu, hX1u2, hssP]
      have hexpu := (runRec_expo Q (bi, αi)).1
      rw [← hu] at hexpu
      have : (Emax : ℤ) < uu := by exact_mod_cast hlowu
      simp only at hexpu; omega
    obtain ⟨D, hD, hDb⟩ := hDexp _ (-1) (un_le _ _) hEu (Or.inr rfl)
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hD
    have := nomerge_bound hC hU P (bi + p3 ei) (-p3 ei) αi p n2 hn2 s hp D hD _ hDb Pmax hpP
    rw [e0] at this
    rw [hXu, hXv]
    have hcomm : (univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi, αi)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi + p3 ei, αi)))) =
        (univ.filter (fun rh : Fin (2 ^ n2) => chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi + p3 ei, αi)) ≠
        chunkRec n2 s ((rh : ℕ) : Z2) (runRec P (bi, αi)))) := by
      ext rh; simp only [mem_filter, mem_univ, true_and]; exact ne_comm
    rw [hcomm]
    refine this.trans (le_of_eq ?_)
    rw [hlenP]; push_cast; ring

/-- The odd count of a split chunk is the sum of the odd counts of its parts. -/
theorem un_split (n1 n2 : ℕ) (s : ℤ) (r1 r2 : Z2) (X : Rec) :
    (un (n1 + n2) (X.1 + p3 X.2 * (r1 + 2 ^ n1 * r2)) : ℤ) =
      un n1 (X.1 + p3 X.2 * r1) + un n2 ((chunkRec n1 0 r1 X).1 + p3 (chunkRec n1 0 r1 X).2 * r2) := by
  have h := congrArg Prod.snd (chunk_split n1 n2 s r1 r2 X)
  simp only [chunkRec] at h ⊢
  linarith

/-- **Step 4.**  If the union bound is below one, a single block residue `r` merges the two copies of every
spectator and moves every record's odd count by less than `T₁ + T₂` from the mean. -/
theorem step4 {C : ℝ} (hC : 0 ≤ C) (hU : CoalescenceU C) {m : ℕ} (u v : Fin m → Rec) (sp : Fin m → Prop)
    (Q : List Chunk) (LQ : ℕ) (hLQ : len Q ≤ LQ) (b : Fin m → Z2) (α e : Fin m → ℤ)
    (hu : ∀ i, sp i → u i = runRec Q (b i, α i)) (hv : ∀ i, sp i → v i = runRec Q (b i + p3 (e i), α i))
    (Emax Gap0 : ℕ) (he : ∀ i, sp i → |e i| ≤ Emax) (hgap : ∀ i, sp i → |(v i).2 - (u i).2| ≤ Gap0)
    (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (s : ℤ) (T1 T2 : ℝ) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hlow : (Emax : ℝ) + T1 ≤ n1 / 2) (Pmax : ℕ) (hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax)
    (hnum : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
        Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2) :
    ∃ rl rh : ℕ, (∀ i, sp i → chunkRec (n1 + n2) s (rl + 2 ^ n1 * rh) (u i) =
        chunkRec (n1 + n2) s (rl + 2 ^ n1 * rh) (v i)) ∧
      ∀ k : Fin m × Bool, |(un (n1 + n2) ((recOf u v k).1 + p3 (recOf u v k).2 * (rl + 2 ^ n1 * rh)) : ℝ) -
        (n1 + n2 : ℝ) / 2| < T1 + T2 := by
  have hB : 0 ≤ C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
      Real.sqrt n2 * 2 ^ n2 := by positivity
  set B := C * (1 + Pmax + Real.sqrt (2 * (LQ + n1 + (LQ + n1 + Emax) + Pmax + 2))) /
      Real.sqrt n2 * 2 ^ n2 with hBdef
  have cκ : (Fintype.card (Fin m × Bool) : ℝ) = m * 2 := by simp
  have cι : (Fintype.card (Fin m) : ℝ) = m := by simp
  have cα : (Fintype.card (Fin (2 ^ n1)) : ℝ) = 2 ^ n1 := by simp
  have cβ : (Fintype.card (Fin (2 ^ n2)) : ℝ) = 2 ^ n2 := by simp
  have hnum' : (Fintype.card (Fin m × Bool) : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) *
      Fintype.card (Fin (2 ^ n2)) + Fintype.card (Fin (2 ^ n1)) * (Fintype.card (Fin m × Bool) *
      (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) + Fintype.card (Fin (2 ^ n1)) * (Fintype.card (Fin m) * B) <
      Fintype.card (Fin (2 ^ n1)) * Fintype.card (Fin (2 ^ n2)) := by
    rw [cκ, cι, cα, cβ]; exact hnum
  have h3 : ∀ (i : Fin m) (x : Fin (2 ^ n1)), sp i →
      (∀ k, ¬ Dev n1 T1 (recOf u v k) ((x : ℕ) : Z2)) →
      ((univ.filter (fun y : Fin (2 ^ n2) => chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (u i)) ≠
        chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (v i)))).card : ℝ) ≤ B := by
    intro i x hi hg
    refine (spect_bound hC hU u v Q (b i) (α i) (e i) i (hu i hi) (hv i hi) Emax Gap0 (he i hi)
      (hgap i hi) n1 n2 hn2 s T1 hlow Pmax hP _ (hg (i, false)) (hg (i, true))).trans ?_
    rw [hBdef]
    have hq : ((len Q : ℕ) : ℝ) ≤ LQ := by exact_mod_cast hLQ
    gcongr
  obtain ⟨x, y, g1, g2, g3⟩ := exists_good_pair (α := Fin (2 ^ n1)) (β := Fin (2 ^ n2))
    (κ := Fin m × Bool) (ι := Fin m)
    (fun k x => Dev n1 T1 (recOf u v k) ((x : ℕ) : Z2))
    (fun k x y => Dev n2 T2 (chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)) ((y : ℕ) : Z2))
    sp (fun i x y => chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (u i)) ≠
        chunkRec n2 s ((y : ℕ) : Z2) (chunkRec n1 0 ((x : ℕ) : Z2) (v i)))
    _ _ B
    (fun k => count_dev n1 hn1 T1 hT1 _)
    (fun k x => count_dev n2 hn2 T2 hT2 _)
    (fun i x hi hg => by convert h3 i x hi hg) hB hnum'
  refine ⟨x, y, fun i hi => ?_, fun k => ?_⟩
  · rw [chunk_split, chunk_split]
    have := g3 i hi
    push Not at this
    exact_mod_cast this
  · have a1 := g1 k
    have a2 := g2 k
    simp only [Dev, not_or, not_le] at a1 a2
    have hs := un_split n1 n2 s ((x : ℕ) : Z2) ((y : ℕ) : Z2) (recOf u v k)
    have hs' : (un (n1 + n2) ((recOf u v k).1 + p3 (recOf u v k).2 * (((x : ℕ) : Z2) + 2 ^ n1 * ((y : ℕ) : Z2))) : ℝ) =
        un n1 ((recOf u v k).1 + p3 (recOf u v k).2 * ((x : ℕ) : Z2)) +
        un n2 ((chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)).1 +
          p3 (chunkRec n1 0 ((x : ℕ) : Z2) (recOf u v k)).2 * ((y : ℕ) : Z2)) := by exact_mod_cast hs
    rw [hs', abs_lt]; constructor <;> linarith

end Collatz.Adic

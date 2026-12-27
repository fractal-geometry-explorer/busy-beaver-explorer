import Swp

/-!
# Thousands of bounces at once, outside a crossing

Two zones that agree near the head and whose difference `D` is divisible by `(1 + z²)^J` go through the same `J` bounces:
the same places of the turns, the same frozen word.  The difference follows a linear rule (`OkT`).  So the far part of a
zone can be folded to a short one, the bounces run on the short zone, and the far part be put back at the end (`blkT`).
-/

namespace H75625

open TM Shift

/-! ## Divisibility and classes -/

def Dv (j x : Nat) : Prop := ∃ q, x = Si j q
def DvU (j d : Nat) : Prop := ∀ b, Dv j (U d b)

theorem Dv.xor {j x y : Nat} (h : Dv j x) (h' : Dv j y) : Dv j (x ^^^ y) := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := h'; exact ⟨p ^^^ q, by rw [Si_xor, hp, hq]⟩

theorem Dv.shl {j x : Nat} (h : Dv j x) (k : Nat) : Dv j (x <<< k) := by
  obtain ⟨p, hp⟩ := h; exact ⟨p <<< k, by rw [Si_shl, hp]⟩

theorem Dv.mono {i j x : Nat} (h : Dv j x) (hi : i ≤ j) : Dv i x := by
  obtain ⟨p, hp⟩ := h; exact ⟨Si (j - i) p, by rw [← Si_add, hp, show i + (j - i) = j by omega]⟩

theorem DvU.mono {i j d : Nat} (h : DvU j d) (hi : i ≤ j) : DvU i d := fun b => (h b).mono hi

/-- Places that are 0 in `(1 + z²) x` are 0 in `x`, if two places before them the same holds. -/
theorem U_zero_on {x : Nat} (P : Nat → Prop) (hP : ∀ k, P k → 2 ≤ k → P (k - 2)) (h : ∀ k, P k → (U 2 x).testBit k = false) :
    ∀ k, P k → x.testBit k = false := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have := h k hk
    simp only [U, Nat.testBit_xor, Nat.testBit_shiftLeft] at this
    by_cases h2 : 2 ≤ k
    · rw [ih (k - 2) (by omega) (hP k hk h2)] at this
      simpa using this
    · simpa [show ¬ k ≥ 2 by omega] using this

theorem Si_zero_on {x : Nat} (P : Nat → Prop) (hP : ∀ k, P k → 2 ≤ k → P (k - 2)) (j : Nat) :
    (∀ k, P k → (Si j x).testBit k = false) → ∀ k, P k → x.testBit k = false := by
  induction j with
  | zero => exact fun h => h
  | succ j ih => exact fun h => ih (U_zero_on P hP h)

theorem shr_shl {x R : Nat} (h : ∀ k, k < R → x.testBit k = false) : (x >>> R) <<< R = x := by
  apply ext; intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i ≥ R
  · simp [hi, show R + (i - R) = i by omega]
  · simp [hi, h i (by omega)]

/-- Taking a factor out again. -/
theorem Dv.cancel {j j2 x R : Nat} (h : Dv (j + j2) ((Si j x) <<< R)) : Dv j2 x := by
  obtain ⟨q, hq⟩ := h
  rw [← Si_shl, Si_add] at hq
  have h1 := Si_inj hq
  have h2 : ∀ k, k < R → q.testBit k = false := by
    apply Si_zero_on (fun k => k < R) (fun k h _ => by omega) j2
    intro k hk
    rw [← h1, Nat.testBit_shiftLeft]; simp [show ¬ k ≥ R by omega]
  refine ⟨q >>> R, ?_⟩
  apply shl_inj (k := R)
  rw [h1, ← Si_shl, shr_shl h2]

/-- All bits of `x` lie at places `≥ M` of the class of `n`. -/
def Cl (x n M : Nat) : Prop := ∀ k, x.testBit k = true → M ≤ k ∧ k % 2 = n % 2

/-- From place `M` on, the bits of `x` lie in the class of `n`. -/
def Kl (x n M : Nat) : Prop := ∀ k, M ≤ k → x.testBit k = true → k % 2 = n % 2

theorem Cl.zero {x n M k : Nat} (h : Cl x n M) (hk : k < M ∨ k % 2 ≠ n % 2) : x.testBit k = false := by
  cases hh : x.testBit k with
  | false => rfl
  | true => have := h k hh; omega

theorem Kl.zero {x n M k : Nat} (h : Kl x n M) (hM : M ≤ k) (hk : k % 2 ≠ n % 2) : x.testBit k = false := by
  cases hh : x.testBit k with
  | false => rfl
  | true => have := h k hM hh; omega

theorem Cl.xor {x y n M : Nat} (h : Cl x n M) (h' : Cl y n M) : Cl (x ^^^ y) n M := by
  intro k hk
  rw [Nat.testBit_xor] at hk
  cases hx : x.testBit k with
  | true => exact h k hx
  | false => rw [hx] at hk; exact h' k (by simpa using hk)

/-! ## Two zones at once -/

/-- The row of the zone `w + D` is `F + z G` with `(1 + z²) G = D + a zⁿ (1 + z^d)`. -/
theorem Row.lift {w n F D G d M : Nat} {a : Bool} (h : Row w n F a) (hw : w < 2 ^ n) (hd : d % 2 = 0) (hM : M ≤ n)
    (hD : Cl D n M) (hDl : D < 2 ^ (n + d)) (hG : U 2 G = D ^^^ U d (a.toNat <<< n)) :
    Cl G n M ∧ Row (w ^^^ D) (n + d) (F ^^^ (G <<< 1)) a := by
  have hn := h.pos
  have hb : ∀ k, (U 2 G).testBit k = bne (D.testBit k) (bne (a && decide (k = n)) (a && decide (k = n + d))) := by
    intro k
    rw [hG]
    simp only [U, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have e : ∀ j, a.toNat.testBit j = (a && decide (j = 0)) := by
      intro j; cases a
      · simp
      · cases j with
        | zero => rfl
        | succ j => simp [Nat.testBit_succ]
    simp only [e]
    congr 1
    by_cases h1 : k = n
    · subst h1
      by_cases h2 : d = 0
      · subst h2; simp
      · simp [h2, show ¬ k ≤ k - d by omega]
    · by_cases h2 : k = n + d
      · subst h2; simp
      · have e1 : (decide (k ≥ n) && (a && decide (k - n = 0))) = false := by
          by_cases h3 : k ≥ n
          · simp [show k - n ≠ 0 by omega]
          · simp [h3]
        have e2 : (decide (k ≥ d) && (decide (k - d ≥ n) && (a && decide (k - d - n = 0)))) = false := by
          by_cases h3 : k ≥ d
          · by_cases h4 : k - d ≥ n
            · simp [show k - d - n ≠ 0 by omega]
            · simp [h4]
          · simp [h3]
        rw [e1, e2]; simp [h1, h2]
  have hz : ∀ k, (k < M ∨ k % 2 ≠ n % 2) → G.testBit k = false := by
    apply U_zero_on (fun k => k < M ∨ k % 2 ≠ n % 2) (fun k h h2 => by omega)
    intro k hk
    rw [hb, hD.zero hk]
    have h1 : k ≠ n := by omega
    have h2 : k ≠ n + d := by omega
    simp [h1, h2]
  have hC : Cl G n M := by
    intro k hk
    apply Classical.byContradiction; intro hc
    rw [hz k (by omega)] at hk; exact absurd hk (by decide)
  -- the top
  have hhi : ∀ k, n + d ≤ k + 1 → G.testBit k = false := by
    intro k hk
    apply Classical.byContradiction; intro hc
    have hc : G.testBit k = true := by simpa using hc
    -- follow the bit upwards
    have up : ∀ i, G.testBit (k + 2 * i) = true ∧ True := by
      intro i
      induction i with
      | zero => exact ⟨hc, trivial⟩
      | succ i ih =>
        refine ⟨?_, trivial⟩
        have := hb (k + 2 * (i + 1))
        have e : (U 2 G).testBit (k + 2 * (i + 1)) = bne (G.testBit (k + 2 * (i + 1))) (G.testBit (k + 2 * i)) := by
          simp only [U, Nat.testBit_xor, Nat.testBit_shiftLeft]
          rw [show k + 2 * (i + 1) - 2 = k + 2 * i by omega]
          simp [show k + 2 * (i + 1) ≥ 2 by omega]
        rw [e, ih.1, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hDl (Nat.pow_le_pow_right (by omega) (by omega)))] at this
        have h1 : k + 2 * (i + 1) ≠ n := by omega
        have h2 : k + 2 * (i + 1) ≠ n + d := by omega
        revert this
        simp [h1, h2]
    have := (up G).1
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega)))] at this
    exact absurd this (by decide)
  have g1 : ∀ k, (G <<< 1).testBit (k + 1) = G.testBit k := by
    intro k; rw [Nat.testBit_shiftLeft]; simp
  have g0 : (G <<< 1).testBit 0 = false := by rw [Nat.testBit_shiftLeft]; rfl
  have rec2 : ∀ k, bne (G.testBit (k + 2)) (G.testBit k) = (U 2 G).testBit (k + 2) := by
    intro k; simp [U]
  refine ⟨hC, ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
  · apply Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega)))
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases i with
    | zero => exact g0
    | succ i => rw [g1]; exact hhi i hi
  · -- the first two places
    have h1 := hb 0
    have e : (U 2 G).testBit 0 = G.testBit 0 := by simp [U, Nat.testBit_xor, Nat.testBit_shiftLeft]
    rw [e] at h1
    have h2 : (a && decide (0 = n)) = false := by simp [show ¬ 0 = n by omega]
    have h3 : (a && decide (0 = n + d)) = false := by simp [show ¬ 0 = n + d by omega]
    rw [h2, h3] at h1
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, g0, g1 0, h1]
    have := h.low
    revert this
    cases F.testBit 0 <;> cases F.testBit 1 <;> cases w.testBit 0 <;> cases D.testBit 0 <;> simp
  · intro k hk
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, g1 (k + 1)]
    have hU := hb (k + 1)
    have e : (U 2 G).testBit (k + 1) = bne (G.testBit (k + 1)) ((G <<< 1).testBit k) := by
      cases k with
      | zero => rw [g0]; simp [U, Nat.testBit_xor, Nat.testBit_shiftLeft]
      | succ k => rw [g1, rec2]
    rw [e] at hU
    have h3 : (a && decide (k + 1 = n + d)) = false := by simp [show ¬ k + 1 = n + d by omega]
    rw [h3] at hU
    by_cases hkn : k + 1 < n
    · have h2 : (a && decide (k + 1 = n)) = false := by simp [show ¬ k + 1 = n by omega]
      rw [h2] at hU
      have := h.rec' k hkn
      revert this hU
      cases F.testBit k <;> cases F.testBit (k + 2) <;> cases w.testBit (k + 1) <;> cases D.testBit (k + 1) <;>
        cases G.testBit (k + 1) <;> cases (G <<< 1).testBit k <;> simp
    · have hF : F.testBit k = (a && decide (k + 1 = n)) := by
        by_cases h4 : k + 1 = n
        · rw [show k = n - 1 by omega, h.top]; simp [show n - 1 + 1 = n by omega]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)))]
          simp [h4]
      have hF2 : F.testBit (k + 2) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hw2 : w.testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hF, hF2, hw2]
      revert hU
      cases (a && decide (k + 1 = n)) <;> cases D.testBit (k + 1) <;>
        cases G.testBit (k + 1) <;> cases (G <<< 1).testBit k <;> simp
  · rw [Nat.testBit_xor]
    have hDn : D.testBit (n + d) = false := Nat.testBit_lt_two_pow hDl
    have hU := hb (n + d)
    rw [hDn] at hU
    by_cases h1 : n + d = 1
    · have e1 : n = 1 := by omega
      have e2 : d = 0 := by omega
      subst e1; subst e2
      have := h.top
      rw [show 1 + 0 - 1 = 0 by rfl, g0]; simpa using this
    · have e1 := rec2 (n + d - 2)
      rw [show n + d - 2 + 2 = n + d by omega, hU, hhi (n + d) (by omega)] at e1
      have e2 := g1 (n + d - 2)
      rw [show n + d - 2 + 1 = n + d - 1 by omega] at e2
      rw [e2]
      by_cases h2 : d = 0
      · subst h2
        rw [show n + 0 - 1 = n - 1 by omega, h.top]
        simp at e1
        rw [show n + 0 - 2 = n - 2 by omega, e1]; simp
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n + d - 1)))]
        simp [h2] at e1
        rw [e1]; simp

/-- Two rows with the same letters near the head and only one class of places beyond stop at the same place. -/
theorem no11_lift {F G n M i : Nat} (hG : Cl G n M) (hF : ∀ k, M ≤ k → F.testBit k = true → k % 2 = (n + 1) % 2)
    (hno : ∀ k, i ≤ k → (F.testBit (k + 1) && F.testBit k) = false) :
    ∀ k, i ≤ k → ((F ^^^ (G <<< 1)).testBit (k + 1) && (F ^^^ (G <<< 1)).testBit k) = false := by
  intro k hk
  have g1 : ∀ j, (G <<< 1).testBit j = true → M + 1 ≤ j ∧ j % 2 = (n + 1) % 2 := by
    intro j hj
    rw [Nat.testBit_shiftLeft] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    have := hG _ hj.2; omega
  have hb : ∀ j, M ≤ j → (F ^^^ (G <<< 1)).testBit j = true → j % 2 = (n + 1) % 2 := by
    intro j h1 h2
    rw [Nat.testBit_xor] at h2
    cases h3 : F.testBit j with
    | true => exact hF j h1 h3
    | false => rw [h3] at h2; exact (g1 j (by simpa using h2)).2
  by_cases h1 : M ≤ k
  · cases h2 : (F ^^^ (G <<< 1)).testBit (k + 1) with
    | false => rfl
    | true =>
      cases h3 : (F ^^^ (G <<< 1)).testBit k with
      | false => rfl
      | true => have := hb _ (by omega) h2; have := hb _ h1 h3; omega
  · have e : ∀ j, j ≤ M → (F ^^^ (G <<< 1)).testBit j = F.testBit j := by
      intro j hj
      rw [Nat.testBit_xor]
      cases h2 : (G <<< 1).testBit j with
      | false => simp
      | true => have := g1 j h2; omega
    rw [e _ (by omega), e _ (by omega)]; exact hno k hk

/-- The row of a zone that is in one class from `M` on is in the other class from `M` on. -/
theorem Row.cls {w n F M : Nat} {a : Bool} (h : Row w n F a) (hK : Kl w n M) :
    ∀ k, M ≤ k + 1 → F.testBit k = true → k % 2 = (n + 1) % 2 := by
  have : ∀ u k, n ≤ k + u → M ≤ k + 1 → F.testBit k = true → k % 2 = (n + 1) % 2 := by
    intro u
    induction u with
    | zero =>
      intro k h1 _ h2
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)))] at h2
      exact absurd h2 (by decide)
    | succ u ih =>
      intro k h1 hM h2
      apply Classical.byContradiction; intro hc
      by_cases h3 : k + 1 < n
      · have h4 := h.rec' k h3
        have h5 : w.testBit (k + 1) = false := hK.zero (by omega) (by omega)
        rw [h2, h5] at h4
        have h6 : F.testBit (k + 2) = true := by revert h4; cases F.testBit (k + 2) <;> simp
        by_cases h7 : n ≤ k + 2 + u
        · have := ih (k + 2) h7 (by omega) h6; omega
        · omega
      · by_cases h4 : n ≤ k
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) h4))] at h2
          exact absurd h2 (by decide)
        · omega
  exact fun k => this n k (by omega)

/-- **The two zones take the same bounce.** -/
theorem Swp.lift {w n t m D d M : Nat} {r : Sw} (h : Swp w n t m r) (hw : w < 2 ^ n) (hd : d % 2 = 0) (hM : M ≤ n)
    (hi : r.i + 1 ≤ M) (hK : Kl w n M) (hD : Cl D n M) (hDl : D < 2 ^ (n + d))
    (hv : Dv 1 D) (hv' : DvU 1 d) :
    ∃ D', (U 2 D') <<< r.i = (D <<< r.c) ^^^ U d ((r.a.toNat <<< n) <<< r.c) ∧ Cl D' (n + r.c - r.i) (M + r.c - r.i) ∧
      D' < 2 ^ (n + r.c - r.i + d) ∧ Swp (w ^^^ D) (n + d) t m { r with W := r.W ^^^ D', nW := r.nW + d } ∧
      Kl r.W (n + r.c - r.i) (M + r.c - r.i) ∧ r.W < 2 ^ (n + r.c - r.i) ∧ r.nW + 1 = n + r.c - r.i := by
  obtain ⟨g1, hg1⟩ := hv
  obtain ⟨g2, hg2⟩ := hv' (r.a.toNat <<< n)
  have hG : U 2 (g1 ^^^ g2) = D ^^^ U d (r.a.toNat <<< n) := by rw [hg2, hg1]; exact U_xor _ _ _
  generalize g1 ^^^ g2 = G at hG
  cases h with
  | zone F row h0 h1 hno hW hn hc ht hmm =>
    obtain ⟨hC, hR⟩ := row.lift hw hd hM hD hDl hG
    have hcl := row.cls hK
    have hin : r.i + 1 < n := by
      apply Classical.byContradiction; intro hc
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le row.lt (Nat.pow_le_pow_right (by omega) (by omega)))] at h1
      exact absurd h1 (by decide)
    have hz : ∀ k, k < r.i → G.testBit k = false := fun k hk => hC.zero (by omega)
    have hGs := shr_shl hz
    have hsame : ∀ j, j ≤ M → (F ^^^ (G <<< 1)).testBit j = F.testBit j := by
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases h3 : j ≥ 1
      · rw [hC.zero (by omega)]; simp
      · simp [h3]
    refine ⟨G >>> r.i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← U_shl, hGs, hG, hc]; rfl
    · intro k hk
      rw [Nat.testBit_shiftRight] at hk
      have := hC _ hk; omega
    · apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [Nat.testBit_shiftRight]
      have h3 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR.lt (Nat.pow_le_pow_right (by omega) (by omega : n + d ≤ r.i + k + 1)))
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le row.lt (Nat.pow_le_pow_right (by omega) (by omega : n ≤ r.i + k + 1))),
        Nat.testBit_shiftLeft] at h3
      simpa using h3
    · refine .zone (F ^^^ (G <<< 1)) hR (by rw [hsame r.i (by omega)]; exact h0) (by rw [hsame (r.i + 1) hi]; exact h1)
        (fun k hk => no11_lift hC (fun k h3 h4 => hcl k (by omega) h4) (i := r.i + 1) (fun k hk => hno k (by omega)) k (Nat.succ_le_of_lt hk)) ?_ (by simp only [hn]; omega) hc ?_ hmm
      · simp only [hW]
        rw [shr_xor]
        congr 1
        rw [show r.i + 1 = 1 + r.i by omega, Nat.shiftRight_add, shl_shr]
      · simp only [ht]
        have : ∀ (i A B t : Nat), (∀ k, k < i → A.testBit k = B.testBit k) → rv i A t = rv i B t := by
          intro i
          induction i with
          | zero => intro _ _ _ _; rfl
          | succ i ih =>
            intro A B t h
            rw [rv, rv, h 0 (by omega), ih (A >>> 1) (B >>> 1) _ (fun k hk => by rw [tb1, tb1]; exact h _ (by omega))]
        apply this
        intro k hk
        rw [F_bits (F := F) rfl, F_bits (F := F ^^^ (G <<< 1)) rfl, hsame _ (by omega), hsame _ (by omega)]
    · intro k hk h3
      rw [hW, Nat.testBit_shiftRight] at h3
      have := hcl _ (by omega) h3; omega
    · rw [hW]
      apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [Nat.testBit_shiftRight]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le row.lt (Nat.pow_le_pow_right (by omega) (by omega)))
    · omega
  | word F row hno hg hW hn hc hi0 ht =>
    obtain ⟨hC, hR⟩ := row.lift hw hd hM hD hDl hG
    have hcl := row.cls hK
    have h00 : (F ^^^ (G <<< 1)).testBit 0 = F.testBit 0 := by
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]; simp
    have hgl : (go m (F.testBit 0) 0 0 t).g < 2 ^ (go m (F.testBit 0) 0 0 t).c := (go_ok m _ 0 0 t [] [] (by simp)).1
    refine ⟨G <<< r.c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hi0, Nat.shiftLeft_zero, U_shl 2 G, hG, shl_xor, U_shl d (r.a.toNat <<< n)]
    · intro k hk
      rw [Nat.testBit_shiftLeft] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      have := hC _ hk.2; omega
    · apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [Nat.testBit_shiftLeft]
      have h3 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR.lt (Nat.pow_le_pow_right (by omega) (by omega : n + d ≤ (k - r.c) + 1)))
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le row.lt (Nat.pow_le_pow_right (by omega) (by omega : n ≤ (k - r.c) + 1))),
        Nat.testBit_shiftLeft] at h3
      have h4 : G.testBit (k - r.c) = false := by simpa using h3
      simp [h4]
    · refine .word (F ^^^ (G <<< 1)) hR (fun k => no11_lift hC (fun k h3 h4 => hcl k (by omega) h4) (i := 0) (fun k _ => hno k) k (by omega))
        (by rw [h00]; exact hg) ?_ (by rw [h00]; simp only [hn]; omega) (by rw [h00]; exact hc) hi0 (by rw [h00]; exact ht)
      rw [h00]
      simp only [hW]
      rw [shl_xor, shl_shl, hc, Nat.add_comm 1]
      apply ext; intro i; simp only [Nat.testBit_xor]
      cases (F <<< (go m (F.testBit 0) 0 0 t).c).testBit i <;> cases (go m (F.testBit 0) 0 0 t).g.testBit i <;>
        cases (G <<< ((go m (F.testBit 0) 0 0 t).c + 1)).testBit i <;> rfl
    · intro k hk h3
      rw [hW, Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hgl (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_shiftLeft] at h3
      simp only [Bool.xor_false, Bool.and_eq_true, decide_eq_true_eq] at h3
      have := hcl _ (by omega) h3.2; omega
    · rw [hW]
      apply Nat.xor_lt_two_pow
      · rw [Nat.shiftLeft_eq]
        have := row.lt
        calc F * 2 ^ (go m (F.testBit 0) 0 0 t).c < 2 ^ n * 2 ^ (go m (F.testBit 0) 0 0 t).c :=
              Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
          _ = 2 ^ (n + (go m (F.testBit 0) 0 0 t).c) := by rw [Nat.pow_add]
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.lt_of_lt_of_le hgl (Nat.pow_le_pow_right (by omega) (by omega))
    · omega

/-! ## Runs of bounces -/

/-- A zone `w` of `n` letters that is in one class from `M` on, and the frozen word. -/
structure Z where
  w : Nat
  n : Nat
  s : Nat
  m : Nat
  M : Nat

/-- What a run of `j` bounces did: the new zone, and the rule for the far part (`R`, `L`, `B`), the change of the prefix
and a number of steps. -/
structure Jt where
  j : Nat
  z : Z
  R : Nat
  L : Nat
  B : Nat
  q : Bool
  acc : Nat

def Good (z : Z) : Prop := z.w < 2 ^ z.n ∧ 0 < z.n ∧ z.M ≤ z.n ∧ Kl z.w z.n z.M

/-- The run is right for every zone that differs from `z` by a multiple `D` of `(1 + z²)^j` far from the head. -/
def OkT (z : Z) (o : Jt) : Prop :=
  Good z → Good o.z ∧ ∀ d D, d % 2 = 0 → DvU o.j d → Dv o.j D → Cl D z.n z.M → D < 2 ^ (z.n + d) →
    ∃ D', Cl D' o.z.n o.z.M ∧ D' < 2 ^ (o.z.n + d) ∧ (Si o.j D') <<< o.R = (D <<< o.L) ^^^ U d o.B ∧
      ∀ (p : Bool) (ext : List Bool) (r : Bool), Rch (4 * d * o.j + o.acc) (.T (up (z.w ^^^ D) (z.n + d)) p (up z.s z.m ++ ext) r)
        (.T (up (o.z.w ^^^ D') (o.z.n + d)) (bne p o.q) (up o.z.s o.z.m ++ ext) r)

def idJ (z : Z) : Jt := ⟨0, z, 0, 0, 0, false, 0⟩

theorem idJ_ok (z : Z) : OkT z (idJ z) := by
  intro h
  refine ⟨h, fun d D _ _ _ h1 h2 => ⟨D, h1, h2, ?_, fun p ext r => ⟨0, by simp [idJ], ?_⟩⟩⟩
  · show (D <<< 0) = (D <<< 0) ^^^ U d 0
    rw [U_zero, Nat.xor_zero]
  · simp [idJ, steps]

/-- One bounce. -/
def stepT (z : Z) : Option Jt :=
  match swp z.w z.n (2 * z.s + 1) (z.m + 1) with
  | some r =>
    bif Nat.ble (r.i + 1) z.M then
      some ⟨1, ⟨r.W, r.nW + 1, r.t, r.m, z.M + r.c - r.i⟩, r.i, r.c, (r.a.toNat <<< z.n) <<< r.c, r.a, 2 * z.n + 2 * r.nW⟩
    else none
  | none => none

theorem up_cons (s m : Nat) : up (2 * s + 1) (m + 1) = true :: up s m := up_two s m true

theorem up_top {W n : Nat} (h : W < 2 ^ n) : up W (n + 1) = up W n ++ [false] := by
  rw [up_snoc, Nat.testBit_lt_two_pow h]

theorem stepT_ok {z : Z} {o : Jt} (h : stepT z = some o) : OkT z o := by
  intro hg
  obtain ⟨hw, hn, hM, hK⟩ := hg
  unfold stepT at h
  cases hs : swp z.w z.n (2 * z.s + 1) (z.m + 1) with
  | none => rw [hs] at h; simp at h
  | some r =>
    rw [hs] at h
    simp only at h
    cases hi : Nat.ble (r.i + 1) z.M with
    | false => rw [hi] at h; simp at h
    | true =>
      rw [hi] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      have hi' := Nat.le_of_ble_eq_true hi
      have hS := (swp_ok hs).1
      have key := fun d D h1 h2 h3 h4 h5 => hS.lift (D := D) (d := d) hw h1 hM hi' hK h4 h5 h3 h2
      constructor
      · obtain ⟨_, _, _, _, _, k1, k2, k3⟩ := key 0 0 rfl (fun b => ⟨0, by rw [Si_zero]; unfold U; simp⟩) ⟨0, by rw [Si_zero]⟩
          (fun k hk => by simp at hk) (by simp [Nat.two_pow_pos])
        refine ⟨?_, by simp, ?_, ?_⟩
        · show r.W < 2 ^ (r.nW + 1); rw [k3]; exact k2
        · show z.M + r.c - r.i ≤ r.nW + 1; omega
        · show Kl r.W (r.nW + 1) _; rw [k3]; exact k1
      · intro d D h1 h2 h3 h4 h5
        obtain ⟨D', e1, e2, e3, e4, k1, k2, k3⟩ := key d D h1 h2 h3 h4 h5
        rw [← k3] at e2 e3 k2
        refine ⟨D', e2, e3, e1, ?_⟩
        intro p ext b
        have := e4.sound [false] ext
        rw [up_cons, List.cons_append] at this
        have h6 := turnT (p := p) (r := b) this.1
        rw [this.2] at h6
        have e5 : up (r.W ^^^ D') (r.nW + 1 + d) = up (r.W ^^^ D') (r.nW + d) ++ [false] := by
          rw [show r.nW + 1 + d = r.nW + d + 1 by omega, up_snoc]
          congr 2
          rw [Nat.testBit_lt_two_pow (show r.W ^^^ D' < 2 ^ (r.nW + d) from e4.bound)]
        show Rch _ _ (.T (up (r.W ^^^ D') (r.nW + 1 + d)) _ _ _)
        rw [e5]
        obtain ⟨k, hk, h7⟩ := h6
        refine ⟨k, ?_, h7⟩
        simp only [List.length_append, up_length, List.length_cons, List.length_nil] at hk
        show 4 * d * 1 + (2 * z.n + 2 * r.nW) ≤ k
        omega

/-- Two runs in a row. -/
def comp (o1 o2 : Jt) : Jt :=
  ⟨o1.j + o2.j, o2.z, o1.R + o2.R, o1.L + o2.L, (o1.B <<< o2.L) ^^^ ((Sk o1.j o2.B) <<< o1.R), bne o1.q o2.q, o1.acc + o2.acc⟩

theorem comp_ok {z : Z} {o1 o2 : Jt} (h1 : OkT z o1) (h2 : OkT o1.z o2) (hj : o1.j < 2 ^ 64) : OkT z (comp o1 o2) := by
  intro hg
  obtain ⟨g1, k1⟩ := h1 hg
  obtain ⟨g2, k2⟩ := h2 g1
  refine ⟨g2, ?_⟩
  intro d D hd hU hD hC hl
  change DvU (o1.j + o2.j) d at hU
  change Dv (o1.j + o2.j) D at hD
  obtain ⟨D1, a1, a2, a3, a4⟩ := k1 d D hd (hU.mono (by omega)) (hD.mono (by omega)) hC hl
  have hv : Dv o2.j D1 := by
    apply Dv.cancel (j := o1.j) (R := o1.R)
    rw [a3]; exact (hD.shl _).xor (hU _)
  obtain ⟨D2, b1, b2, b3, b4⟩ := k2 d D1 hd (hU.mono (by omega)) hv a1 a2
  refine ⟨D2, b1, b2, ?_, ?_⟩
  · show (Si (o1.j + o2.j) D2) <<< (o1.R + o2.R) = (D <<< (o1.L + o2.L)) ^^^ U d ((o1.B <<< o2.L) ^^^ ((Sk o1.j o2.B) <<< o1.R))
    rw [Sk_eq hj, Si_add, Nat.add_comm o1.R, ← shl_shl, ← Si_shl, b3, Si_xor, Si_shl, Si_U, shl_xor, shl_comm, a3,
      shl_xor, shl_shl, U_xor, U_shl, U_shl, Nat.xor_assoc]
  · intro p ext r
    have := (a4 p ext r).seq (b4 (bne p o1.q) ext r)
    obtain ⟨k, hk, hs⟩ := this
    refine ⟨k, ?_, ?_⟩
    · show 4 * d * (o1.j + o2.j) + (o1.acc + o2.acc) ≤ k
      rw [Nat.mul_add]; omega
    · have e : bne (bne p o1.q) o2.q = bne p (bne o1.q o2.q) := by cases p <;> cases o1.q <;> cases o2.q <;> rfl
      rw [e] at hs; exact hs

end H75625

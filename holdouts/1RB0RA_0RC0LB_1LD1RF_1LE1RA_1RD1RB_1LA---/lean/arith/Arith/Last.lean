import Arith.Window

/-! # The end: all blocks up to a fatal one -/

namespace H97509
open Real

variable {K : Prec} {Dead : Nums → Prop}

/-- the first step, when up to 3 was added to the block: both parities -/
def wrun0 (K : Prec) (ks : List (ℕ × (ℤ × ℤ))) (S : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  match ks with
  | [] => none
  | (_, i) :: ks => match wsteps K 0 i S, wsteps K 1 i S with
    | some a, some b => wrun K ks (a ++ b)
    | _, _ => none

theorem wrun0_sound (H : Rules Dead) (hK : K.Ok) {z : ℕ} (y : List ℕ) {ks : List (ℕ × (ℤ × ℤ))} {b : ℕ} {bs : List ℕ} {S S' : List (ℕ × ℕ)}
    (hf : Fits K z ks (b :: bs)) (h : wrun0 K ks S = some S') {l x j : ℕ} (hj : j ≤ 3) (hl : 2*K.E + 40 ≤ l + 3*z) (hx : Fit (l+3*z) x)
    (hs : (l, x%2) ∈ S) :
    DeadAt Dead (l+3*z) x ((b+j) :: bs ++ y) ∨ ∃ l' x', (l', x'%2) ∈ S' ∧ Mid (l+3*z) x ((b+j) :: bs ++ y) (l'+3*z) x' y ∧ Fit (l'+3*z) x' ∧
      l + 3*z ≤ l' + 3*z := by
  cases ks with
  | nil => cases h
  | cons k ks =>
    obtain ⟨q, i⟩ := k
    obtain ⟨_, _, e0, hb, _, hf⟩ := hf
    cases e0
    unfold wrun0 at h
    simp only at h
    split at h
    · rename_i A B hA hB
      obtain ⟨S2, h2, h3⟩ : ∃ S1, wstep K ((b+j) % 2) i (l, x%2) = some S1 ∧ ∀ t ∈ S1, t ∈ A ++ B := by
        rcases Nat.mod_two_eq_zero_or_one (b+j) with e | e <;> rw [e]
        · obtain ⟨S1, a1, a2⟩ := wsteps_mem hA _ hs
          exact ⟨S1, a1, fun t ht => List.mem_append_left _ (a2 t ht)⟩
        · obtain ⟨S1, a1, a2⟩ := wsteps_mem hB _ hs
          exact ⟨S1, a1, fun t ht => List.mem_append_right _ (a2 t ht)⟩
      have h2' := wstep_sh (K := K) ((b+j) % 2) z i (l, x%2)
      rw [h2] at h2'
      rcases wstep_sound H hK (c := j) hb hj (bs ++ y) hl hx rfl h2' with d | ⟨s, hs', x', g, hx', e, le⟩
      · exact .inl d
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs'
        simp only at g hx' e le
        rcases wrun_sound H hK y ks bs _ S' hf h t.1 x' (by omega) hx' (by rw [e]; exact h3 t ht) with d | ⟨l2, x2, m2, g2, f2, le2⟩
        · exact .inl (g.dead H d)
        · exact .inr ⟨l2, x2, m2, g.trans g2, f2, by omega⟩
    · cases h

/-- the check at the end: every state with the parity `κ` halts at the block of size `i` -/
def wend (K : Prec) (z κ : ℕ) (i : ℤ × ℤ) (S : List (ℕ × ℕ)) : Bool :=
  S.all fun s => (s.1 + z + s.2 + pv (s.1+1)) % 2 ≠ κ ∨ wz K 1 s.1 s.2 0 i = some none

/-- the states at levels from `a` on, `n` levels -/
def wstart (a n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun i => [(a+i, 0), (a+i, 1)]

theorem mem_wstart {a n l p : ℕ} (h1 : a ≤ l) (h2 : l < a + n) (hp : p < 2) : (l, p) ∈ wstart a n := by
  unfold wstart
  rw [List.mem_flatMap]
  refine ⟨l - a, List.mem_range.mpr (by omega), ?_⟩
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp <;> omega

/-- **All blocks up to a fatal one.**  `p` and `f :: q` are blocks known by their ratios, `y` too; `y :: bs` is known by size. -/
theorem last_sound (H : Rules Dead) (hK : K.Ok) {m x j f y F : ℕ} {q bs : List ℕ} {g g' : ℝ} {z a1 n1 a2 n2 κ : ℕ}
    {ky : ℕ × (ℤ × ℤ)} {ks : List (ℕ × (ℤ × ℤ))} {i : ℤ × ℤ} {S1 S2 : List (ℕ × ℕ)}
    (hJ : J g m x j) (hg : Grs g (f :: q) g') {t : ℕ} (hf1 : 1 ≤ f) (hf2 : 100 * f ≤ cn t * v m) (hf3 : t = 2 → Far f)
    (hc : Tn t f (q ++ [y]))
    (hy : Fits K z (ky :: ks) (y :: bs)) (hF : In K (sh K z i) F)
    (r1 : wrun0 K (ky :: ks) (wstart a1 n1) = some S1) (r2 : wrun K ks (wstart a2 n2) = some S2)
    (e1 : wend K z κ i S1 = true) (e2 : wend K z κ i S2 = true)
    (lo1 : v (a1 + 3*z + 1) < (f :: q).getLast (by simp)) (lo2 : v (a2 + 3*z + 1) < (f :: q).getLast (by simp) + y)
    (hi1 : g' < (a1 + n1 + 3*z : ℕ)) (hi2 : th y + 12 < (a2 + n2 + 3*z : ℕ))
    (hE1 : 2*K.E + 40 ≤ a1 + 3*z) (hE2 : 2*K.E + 40 ≤ a2 + 3*z)
    (hκ : (m + x + v (m+1) + ((f+j) + q.sum + y + bs.sum)) % 2 = κ) (l : List ℕ) (N : ℕ) :
    Dead ⟨m, x, (f+j) :: q ++ (y :: bs ++ F :: l), N⟩ := by
  -- a state at `F`
  have fin : ∀ {S : List (ℕ × ℕ)} {l' x' : ℕ}, wend K z κ i S = true → (l', x'%2) ∈ S → 2*K.E + 40 ≤ l' + 3*z → Fit (l'+3*z) x' →
      Mid m x ((f+j) :: q ++ (y :: bs ++ [F])) (l'+3*z) x' [F] → DeadAt Dead m x ((f+j) :: q ++ (y :: bs ++ [F])) := by
    intro S l' x' he hs hl hx' k
    refine k.dead H ?_
    have h1 := of_decide_eq_true (List.all_eq_true.mp he _ hs)
    have p := k.1
    rcases h1 with h1 | h1
    · refine absurd ?_ h1
      simp only [List.sum_append, List.sum_cons, List.sum_nil, List.cons_append] at p
      have e := pv_eq (l'+1)
      have e' := pv_eq (l'+3*z+1)
      rw [show l'+3*z+1 = l'+1+3*z by omega, pv_add] at e'
      rw [show l'+3*z+1 = l'+1+3*z by omega] at p
      simp only
      omega
    · have h2 := wz_sh (K := K) 1 l' (x'%2) 0 z i
      rw [h1] at h2
      -- the parity of the block does not matter
      have h3 : wz K 1 (l'+3*z) (x'%2) (F%2) (sh K z i) = some none := by
        unfold wz at h2 ⊢
        simp only [wz] at h2 ⊢
        split at h2
        · simp at h2
        · rename_i c; rw [ite_eq_right c]
          split at h2
          · simp at h2
          · rename_i c'; rw [ite_eq_right c']; exact h2
      exact wz_sound H hK hF [] 1 (l'+3*z) (x'%2) (F%2) x' 0 hl hx' rfl (by simp) (by omega) h3
  suffices h : DeadAt Dead m x ((f+j) :: q ++ (y :: bs ++ [F])) by simpa using h l N
  have low : ∀ {a l' : ℕ}, v (a + 3*z + 1) < v (l'+2) → a + 3*z ≤ l' := by
    intro a l' h
    by_contra c
    have := v_mono (show l'+2 ≤ a+3*z+1 by omega)
    omega
  rcases traverse H y q.length q (le_refl _) f t g g' m x j hJ hg hf1 hf2 hf3 hc with d | ⟨l', x', j', k, h', e⟩ | ⟨l', x', k, h', e⟩
  · have := d.app (bs ++ [F]); simpa using this
  · have l1 := low (a := a1) (l' := l') (by omega)
    obtain ⟨l0, rfl⟩ : ∃ l0, l' = l0 + 3*z := ⟨l' - 3*z, by omega⟩
    have up : l0 + 3*z < a1 + n1 + 3*z := by
      have h1 := h'.le
      have : ((l0 + 3*z : ℕ):ℝ) ≤ ((l0 + 3*z + ps (l0+3*z) x' : ℕ):ℝ) := by exact_mod_cast (by omega)
      have h2 : (0:ℝ) ≤ if j' = 0 then 0 else 2 := by split <;> norm_num
      have : ((l0 + 3*z : ℕ):ℝ) < ((a1 + n1 + 3*z : ℕ):ℝ) := by linarith
      exact_mod_cast this
    have k' := k.app (bs ++ [F])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at k'
    rcases wrun0_sound H hK [F] hy r1 h'.j3 (by omega) ⟨h'.x1, h'.x2⟩ (mem_wstart (a := a1) (n := n1) (by omega) (by omega) (Nat.mod_lt _ two_pos)) with d | ⟨l2, x2, m2, g2, f2, le2⟩
    · have := k'.dead H (by simpa using d); simpa using this
    · exact fin e1 m2 (by omega) f2 (by simpa using k'.trans (by simpa using g2))
  · have l1 := low (a := a2) (l' := l') (by omega)
    obtain ⟨l0, rfl⟩ : ∃ l0, l' = l0 + 3*z := ⟨l' - 3*z, by omega⟩
    have up : l0 + 3*z < a2 + n2 + 3*z := by
      have h1 := h'.le
      simp only [ite_true, add_zero] at h1
      have : ((l0 + 3*z : ℕ):ℝ) ≤ ((l0 + 3*z + ps (l0+3*z) x' : ℕ):ℝ) := by exact_mod_cast (by omega)
      have : ((l0 + 3*z : ℕ):ℝ) < ((a2 + n2 + 3*z : ℕ):ℝ) := by linarith
      exact_mod_cast this
    have k' := k.app (bs ++ [F])
    obtain ⟨_, _, e0, _, _, hf⟩ := hy
    cases e0
    rcases wrun_sound H hK [F] ks bs _ S2 hf r2 l0 x' (by omega) ⟨h'.x1, h'.x2⟩ (mem_wstart (a := a2) (n := n2) (by omega) (by omega) (Nat.mod_lt _ two_pos)) with d | ⟨l2, x2, m2, g2, f2, le2⟩
    · have := k'.dead H (by simpa using d); simpa using this
    · exact fin e2 m2 (by omega) f2 (by simpa using k'.trans (by simpa using g2))

#print axioms last_sound

end H97509

import Step3a
set_option linter.unusedSimpArgs false

/-! # The words after a collision on a gap 1, view by view -/

namespace H65140
open TM

theorem goodW_ne {V : List Nat} (h : goodW V) : V ≠ [] := by
  intro e; subst e; exact h

theorem ev_cons_odd {c : Nat} {Y : List Nat} (hc : c % 2 = 1) : ev (c :: Y) = false := by
  cases Y with
  | nil => rfl
  | cons y Y => simp [ev, hc]

theorem ev_of_goodW {V : List Nat} (h : goodW V) {j : Nat} (hj : j % 2 = 0) : ev (addj j V) = false := by
  match V, h with
  | [x], _ => rfl
  | b :: y :: V, h => have := h.1; simp only [addj]; exact ev_cons_odd (by omega)

theorem ones_cons (n : Nat) (Y : List Nat) : (1 :: List.replicate n 1) ++ Y = List.replicate (n + 1) 1 ++ Y := by
  simp [List.replicate_succ]

/-- **View A** (`1 (2n+1) V` → `1 1…1 (V+2)`): the number drops by 2, the bits stay. -/
theorem wordA (n : Nat) {V : List Nat} (hV : goodW V) :
    wn ((1 :: List.replicate n 1) ++ addj 2 V) + 2 = wn (wpre 0 n ++ V) ∧
    bw ((1 :: List.replicate n 1) ++ addj 2 V) = bw (wpre 0 n ++ V) ∧
    ev ((1 :: List.replicate n 1) ++ addj 2 V) = false := by
  obtain ⟨a1, a2, a3⟩ := addj_facts (j := 2) (by decide) hV
  have hne := goodW_ne hV
  obtain ⟨v, V', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [ones_cons]
  have h1 := wn_ones (n + 1) _ a3
  have h2 := bw_ones (n + 1) _ a3
  rw [a1] at h1; rw [a2] at h2
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [h2]; simp only [wpre, List.cons_append, List.nil_append, bw_cons]; omega
  rotate_right
  simp only [wpre, List.cons_append, List.nil_append, wn_cons, bw_cons] at *
  · have e1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have e2 : (2 * n + 1 - 1) / 2 = n := by omega
    rw [e1, e2]
    simp only [show (1 + 1) / 2 = 1 from rfl, show (1 - 1) / 2 = 0 from rfl, Nat.pow_one, Nat.pow_zero,
      show 2 ^ (2 / 2) = 2 from rfl] at *
    rw [Nat.pow_succ] at h1 ⊢
    have := Nat.mul_add (2 ^ n * 2) (2 * wn (v :: V')) 1
    have := Nat.mul_assoc (2 ^ n) 2 (wn (v :: V'))
    have := Nat.mul_left_comm (2 ^ n) 2 (wn (v :: V'))
    have := Nat.mul_assoc (2 ^ n * 2) 2 (wn (v :: V'))
    have := Nat.mul_assoc (2 ^ n) 2 (2 * wn (v :: V'))
    have := Nat.mul_add 2 (2 ^ n * wn (v :: V')) (2 ^ n)
    have := Nat.mul_comm (2 ^ n) 2
    have k1 : 2 ^ n * (2 * (2 * wn (v :: V'))) = 4 * (2 ^ n * wn (v :: V')) := by
      rw [Nat.mul_left_comm, Nat.mul_left_comm (2 ^ n) 2, ← Nat.mul_assoc]
    omega
  · rw [List.replicate_succ, List.cons_append]; exact ev_cons_odd (by decide)

theorem mul4 (a b : Nat) : a * (4 * b) = 4 * (a * b) := by rw [Nat.mul_left_comm]

/-- **View B** (`1 (2n+2)` → `3 1…1 2`). -/
theorem wordB (n : Nat) :
    wn (wpre 1 n ++ []) = 1 ∧ wn ((3 :: List.replicate n 1) ++ addj 2 []) + 2 = 2 ^ (bw (wpre 1 n ++ []) + 1) ∧
    bw ((3 :: List.replicate n 1) ++ addj 2 []) = bw (wpre 1 n ++ []) + 1 ∧
    ev ((3 :: List.replicate n 1) ++ addj 2 []) = false := by
  have hne : List.replicate n 1 ++ [2] ≠ [] := by simp
  have h1 := wn_ones n [2] (by simp)
  have h2 := bw_ones n [2] (by simp)
  simp only [addj, List.cons_append, wpre, List.nil_append, List.append_nil]
  rw [wn_three _ hne, bw_three _ hne, h2]
  simp only [wn, bw, wn_cons, bw_cons] at h1 ⊢
  refine ⟨by simp, ?_, by omega, ev_cons_odd (by decide)⟩
  rw [show (1 + 1) / 2 + (2 * n + 2 - 2) / 2 + 1 = n + 2 by omega, pow_succ4]
  omega

/-- **View C** (`3 V` → `V+4`). -/
theorem wordC {V : List Nat} (hV : goodW V) :
    wn ([] ++ addj 4 V) + 2 = wn (wpre 2 0 ++ V) ∧ bw ([] ++ addj 4 V) = bw (wpre 2 0 ++ V) ∧
    ev ([] ++ addj 4 V) = false := by
  obtain ⟨a1, a2, a3⟩ := addj_facts (j := 4) (by decide) hV
  have hne := goodW_ne hV
  simp only [List.nil_append, wpre, List.cons_append]
  rw [wn_three _ hne, bw_three _ hne, a1, a2]
  exact ⟨by simp, by simp; omega, ev_of_goodW hV (by decide)⟩

/-- **View D** (`(2n+5) V` → `3 1…1 (V+2)`). -/
theorem wordD (n : Nat) {V : List Nat} (hV : goodW V) :
    wn ((3 :: List.replicate n 1) ++ addj 2 V) + 2 = wn (wpre 3 n ++ V) ∧
    bw ((3 :: List.replicate n 1) ++ addj 2 V) = bw (wpre 3 n ++ V) ∧
    ev ((3 :: List.replicate n 1) ++ addj 2 V) = false := by
  obtain ⟨a1, a2, a3⟩ := addj_facts (j := 2) (by decide) hV
  have hne := goodW_ne hV
  have hne2 : List.replicate n 1 ++ addj 2 V ≠ [] := by simp [a3]
  have h1 := wn_ones n _ a3
  have h2 := bw_ones n _ a3
  rw [a1] at h1; rw [a2] at h2
  obtain ⟨v, V', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, wpre, List.nil_append]
  rw [wn_three _ hne2, bw_three _ hne2, h2, wn_cons, bw_cons]
  refine ⟨?_, ?_, ev_cons_odd (by decide)⟩
  · rw [show (2 * n + 5 + 1) / 2 = n + 3 by omega, show (2 * n + 5 - 1) / 2 = n + 2 by omega]
    have p3 : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [Nat.pow_add]; omega
    have p2 : 2 ^ (n + 2) = 4 * 2 ^ n := pow_succ4 n
    rw [p3, p2, Nat.mul_assoc]
    simp only [show 2 / 2 = 1 from rfl, Nat.pow_one] at h1
    have := Nat.mul_add (2 ^ n) (2 * wn (v :: V')) 1
    have k1 : 2 ^ n * (2 * wn (v :: V')) = 2 * (2 ^ n * wn (v :: V')) := Nat.mul_left_comm _ _ _
    omega
  · rw [show (2 * n + 5 + 1) / 2 = n + 3 by omega]; simp; omega

/-- **View E** cannot happen: the word `[3, x]`… collides into `[2]` only from a word of number 2 and no bits. -/
theorem wordE : wn (wpre 4 0 ++ []) = 0 ∧ bw (wpre 4 0 ++ []) = 0 := by simp [wpre, wn, bw]

/-- **View F** (`(2n+4)` → `1…1 2`). -/
theorem wordF (n : Nat) :
    wn (wpre 5 n ++ []) = 0 ∧ wn (List.replicate (n + 1) 1 ++ addj 2 []) + 1 = 2 ^ bw (wpre 5 n ++ []) ∧
    bw (List.replicate (n + 1) 1 ++ addj 2 []) = bw (wpre 5 n ++ []) ∧
    ev (List.replicate (n + 1) 1 ++ addj 2 []) = false := by
  have h1 := wn_ones (n + 1) [2] (by simp)
  have h2 := bw_ones (n + 1) [2] (by simp)
  simp only [addj, wpre, List.nil_append, List.append_nil, wn, bw] at h1 h2 ⊢
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [show (2 * n + 4 - 2) / 2 = n + 1 by omega]; omega
  · rw [h2]; omega
  · rw [List.replicate_succ, List.cons_append]; exact ev_cons_odd (by decide)

/-- The anomaly's words: `[1, 2c+2]` becomes `[6]` or `5 1…1 2`. -/
theorem wordX (c : Nat) :
    wn [1, 2 * c + 2] = 1 ∧ bw [1, 2 * c + 2] = c + 1 ∧
    wn (if c = 0 then [6] else 5 :: (List.replicate (c - 1) 1 ++ [] ++ [2])) + 4 = 2 ^ (c + 2) ∧
    bw (if c = 0 then [6] else 5 :: (List.replicate (c - 1) 1 ++ [] ++ [2])) = c + 2 ∧
    ev (if c = 0 then [6] else 5 :: (List.replicate (c - 1) 1 ++ [] ++ [2])) = false := by
  refine ⟨by simp [wn], by simp [bw]; omega, ?_⟩
  cases c with
  | zero => simp [wn, bw, ev]
  | succ c =>
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, List.append_nil]
    have hne : List.replicate c 1 ++ [2] ≠ [] := by simp
    have h1 := wn_ones c [2] (by simp)
    have h2 := bw_ones c [2] (by simp)
    obtain ⟨y, Y, hy⟩ := List.exists_cons_of_ne_nil hne
    rw [hy] at h1 h2 ⊢
    rw [wn_cons, bw_cons, h2]
    simp only [wn, bw] at h1 ⊢
    refine ⟨?_, by omega, ev_cons_odd (by decide)⟩
    rw [show c + 1 + 2 = c + 3 by omega, show (5 + 1) / 2 = 3 from rfl, show (5 - 1) / 2 = 2 from rfl]
    have : 2 ^ (c + 3) = 8 * 2 ^ c := by rw [Nat.pow_add]; omega
    omega

end H65140

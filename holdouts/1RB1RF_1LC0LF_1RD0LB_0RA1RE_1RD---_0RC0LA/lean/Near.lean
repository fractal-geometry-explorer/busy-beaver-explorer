import Ends

/-!
# Where a cluster can end in `3.3`: only at a digit right behind a cluster

`Ends.ends_few` bounds the clusters of the next tape that end in `3.3` by all a's, d's and F's of the old one.  Most of these digits stand
alone in a long gap, and such a digit never makes one.  The digits that can are counted by `near`: an a (`2.5`) directly behind a token other
than W and `3.3`, a d (`4.3`) one W behind such a token or directly behind a `3.3`, and an F (`3.6`) anywhere.  `tau` writes P W at most once for each
of them (`near_tau`), so after a round without them no cluster of the part that `tau` writes ends in `3.3` (`none_near`).
-/

namespace U89727.Near

open TM U89727 GroupPot ReadCert Grow Runs Code Ends

/-- What stands in front of the next token: 0 far from any, 1 one W and a token other than `3.3`, 2 such a token, 3 a `3.3`. -/
def nk (k : Nat) (t : Grp) : Nat := if t = (2, 2) then (if k = 2 then 1 else 0) else if t = (3, 3) then 3 else 2
def nw (k : Nat) (t : Grp) : Nat := if t = (3, 6) ∨ t = (2, 5) ∧ k = 2 ∨ t = (4, 3) ∧ (k = 1 ∨ k = 3) then 1 else 0
/-- The digits right behind a cluster, and the F's. -/
def near : Nat → List Grp → Nat
  | _, [] => 0
  | k, t :: T => nw k t + near (nk k t) T

/-- What may still come, from the state `l` of `tau`, the letter `c` and the class `k`. -/
def ph (l c k : Nat) : Nat :=
  if l = 0 ∨ l = 5 ∨ ((l = 1 ∨ l = 2) ∧ c = 2) ∨ (l = 3 ∧ k ≠ 2) ∨ (l = 4 ∧ k % 2 = 0) then 1 else 0

def okN (l c k : Nat) (t : Grp) : Bool :=
  let r := sC l t
  decide (r.1 < 6) && decide (nk k t < 4) && match (r.2 : List Nat) with
  | [] => decide (ph r.1 c (nk k t) ≤ ph l c k + nw k t)
  | [x] => decide (x < 3) && decide ((if c = 2 ∧ x = 0 then 1 else 0) + ph r.1 x (nk k t) ≤ ph l c k + nw k t)
  | _ => false

theorem all_N : ((List.range 6).all fun l => (List.range 3).all fun c => (List.range 4).all fun k => toks.all fun t => okN l c k t) = true := by
  decide +kernel

theorem near_wr : ∀ (T : List Grp) (l c k : Nat), Grow.Good T → l < 6 → c < 3 → k < 4 → pw c (wr l T) ≤ ph l c k + near k T
  | [], l, c, k, _, _, _, _ => by show Ends.pw c [] ≤ _; simp [Ends.pw]
  | t :: T, l, c, k, hG, hl, hc, hk => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_N l (List.mem_range.mpr hl)) c
      (List.mem_range.mpr hc)) k (List.mem_range.mpr hk)) t (hG t List.mem_cons_self)
    have hG' : Grow.Good T := fun x hx => hG x (List.mem_cons_of_mem _ hx)
    rw [wr_cons, near]
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h1'⟩, h2⟩ := h
    split at h2
    · rename_i e
      rw [e]
      have := near_wr T _ c _ hG' h1 hc h1'
      simp only [decide_eq_true_eq] at h2
      simp only [List.nil_append]; omega
    · rename_i x e
      rw [e]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := near_wr T _ x _ hG' h1 h2.1 h1'
      simp only [List.cons_append, List.nil_append, Ends.pw]; omega
    · cases h2

/-- **`tau` writes P right before W at most once for each digit right behind a cluster and each F.** -/
theorem near_tau (T : List Grp) (hG : Grow.Good T) : pw 0 (tau T) ≤ near 0 T := by
  have := near_wr T 1 0 0 hG (by omega) (by omega) (by omega)
  simpa [tau, ph] using this

/-- `Ends.ends_few` with the digits right behind a cluster only. -/
theorem near_few (T : List Grp) (hG : Grow.Good T) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) (T' : List Grp) (q : Nat) (hf : f.gs = T'.reverse ++ [(1, q)]) (hG' : Grow.Good T') :
    Laws.Unread f ∨ ∃ A B, T' = A ++ B ∧ (B = [] ∨ A.map lt = tau T) ∧ Laws.cou Laws.bd 0 A ≤ near 0 T := by
  have hb := near_tau T hG
  have hc := code_toks q T' hG'
  rcases code_epoch T hG y hu g f j hg hj hn with h | ⟨x, -, h⟩ | ⟨x, h⟩
  · exact Or.inl h
  · rw [hf, hc] at h
    refine Or.inr ⟨T', [], by simp, Or.inl rfl, ?_⟩
    have h1 := bd_pw T' 0 0 hG' (by omega)
    have h2 := pw_append (T'.map lt) x 0
    rw [← h] at h2; omega
  · rw [hf, hc] at h
    have e : (T'.take (tau T).length).map lt = tau T := by rw [List.map_take, ← h]; simp
    refine Or.inr ⟨T'.take (tau T).length, T'.drop (tau T).length, (List.take_append_drop _ _).symm, Or.inr e, ?_⟩
    have h1 := bd_pw (T'.take (tau T).length) 0 0 (fun t ht => hG' t (List.mem_of_mem_take ht)) (by omega)
    rw [e] at h1; omega

/-- **No digit right behind a cluster and no F: no cluster of the part that `tau` writes ends in `3.3`.** -/
theorem none_near (T : List Grp) (hG : Grow.Good T) (h0 : near 0 T = 0) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) (T' : List Grp) (q : Nat) (hf : f.gs = T'.reverse ++ [(1, q)]) (hG' : Grow.Good T') :
    Laws.Unread f ∨ ∃ A B, T' = A ++ B ∧ (B = [] ∨ A.map lt = tau T) ∧ Laws.cou Laws.bd 0 A ≤ 0 := by
  have := near_few T hG y hu g f j hg hj hn T' q hf hG'
  rw [h0] at this; exact this

end U89727.Near

import Charge

/-! # Charges are only made when the first group merges into the front block

`Charge.lean` shows that a list in which every pair of neighbouring groups is neutral (`good`) cannot halt at the
next bounce.  This file shows that the model keeps such lists good, together with the front condition
`n0 + d1 ≡ 1 (mod 3)` and digits at most 2, at every bounce except one kind: the bounce in which the first group
merges into the front block `n0` (`frontMerge`: the list starts with `(0,0), (1,n)`, which `norm` merges into
`n0`, or with `(1,0), (1,n)`, whose decrement leaves `(0,0), (1,n)` and merges it the same way).

* `goodF_step`: from a state with `goodF`, a bounce that is not a front merge leads to a state with `goodF`.
* `halt_needs_front_merge`: if the run from a `goodF` state halts, some state on the way is a front merge.
* `start_goodF`: the state `(0; (1,5), (0,0))` that the machine reaches from blank tape at step 403 is `goodF`.

So the machine halts from blank tape only after a bounce in which the first group runs out into the front block
(in the run this happens in rounds 22, 183, 49,668 and in the A phase of round 16,952,683,091), and then only if a
charge made there leads to a halt.  The exemption for lists made only of empty groups is needed in the A phases,
where the borrow lives on the empty groups at the end. -/

namespace H40361

/-- Every digit is at most 2. -/
def digOK (G : List (Nat × Nat)) : Bool := G.all (fun g => decide (g.1 ≤ 2))

/-- Every group is empty (`n = 0`). -/
def allEmpty (G : List (Nat × Nat)) : Bool := G.all (fun g => g.2 == 0)

/-- The front condition `n0 + d1 ≡ 1 (mod 3)`, not asked of lists of empty groups only. -/
def frontOK (n0 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (d, n) :: l => (n0 + d) % 3 == 1 || allEmpty ((d, n) :: l)

/-- The invariant. -/
def goodF (n0 : Nat) (G : List (Nat × Nat)) : Bool := good G && digOK G && frontOK n0 G

/-- The bounces that merge the first group into the front block. -/
def frontMerge : List (Nat × Nat) → Bool
  | (0, 0) :: (1, _) :: _ => true
  | (1, 0) :: (1, _) :: _ => true
  | _ => false

/-! ## Lemmas on `good` -/

theorem tailFree_head (a b : Nat × Nat) (l : List (Nat × Nat)) : tailFree (a :: l) = tailFree (b :: l) := by
  rcases l with _ | ⟨c, l⟩ <;> rfl

theorem good_cons2 (a b : Nat × Nat) (l : List (Nat × Nat)) :
    good (a :: b :: l) = (tailFree (a :: b :: l) || (pairOK a b && good (b :: l))) := rfl

/-- A group with a nonempty block. -/
def solid (x : Nat × Nat) : Prop := x.2 ≠ 0

theorem tailFree_solid (a x : Nat × Nat) (R : List (Nat × Nat)) (hx : solid x) : tailFree (a :: x :: R) = false := by
  obtain ⟨d, n⟩ := x
  simp only [solid] at hx
  simp [tailFree, hx]

theorem tailFree_solid2 (a b x : Nat × Nat) (A R : List (Nat × Nat)) (hx : solid x) :
    tailFree (a :: b :: (A ++ x :: R)) = false := by
  obtain ⟨d, n⟩ := x
  obtain ⟨bd, bn⟩ := b
  simp only [solid] at hx
  rcases A with _ | ⟨c, A⟩
  · rcases R with _ | ⟨e, R⟩ <;> simp [tailFree, hx]
  · rcases A with _ | ⟨c', A⟩
    · obtain ⟨cd, cn⟩ := c
      simp [tailFree]
    · simp [tailFree]

/-- Replace the end `x :: R` of a good list by a good list `T` that starts with the same digit, when `x` is solid. -/
theorem good_replace : ∀ (A : List (Nat × Nat)) (x : Nat × Nat) (R : List (Nat × Nat)) (t : Nat × Nat)
    (T : List (Nat × Nat)), solid x → t.1 = x.1 → good (A ++ x :: R) = true →
    (good (x :: R) = true → good (t :: T) = true) → good (A ++ t :: T) = true
  | [], _, _, _, _, _, _, h, hT => hT h
  | [a], x, R, t, T, hx, ht, h, hT => by
    simp only [List.cons_append, List.nil_append, good_cons2, tailFree_solid a x R hx, Bool.false_or,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.cons_append, List.nil_append, good_cons2, Bool.or_eq_true, Bool.and_eq_true]
    refine Or.inr ⟨?_, hT h2⟩
    simpa [pairOK, ht] using h1
  | a :: b :: A, x, R, t, T, hx, ht, h, hT => by
    simp only [List.cons_append, good_cons2, tailFree_solid2 a b x A R hx, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := good_replace (b :: A) x R t T hx ht (by simpa using h2) hT
    simp only [List.cons_append, good_cons2, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨h1, by simpa using ih⟩

/-- A passed group `(0, m+1)`. -/
def pg (m : Nat) : Nat × Nat := (0, m + 1)

/-- The passed groups become `(2, m)` and the end `pg last :: R` becomes `T`, which starts with digit 2. -/
theorem good_pass : ∀ (init : List Nat) (last : Nat) (R : List (Nat × Nat)) (t : Nat × Nat) (T : List (Nat × Nat)),
    t.1 = 2 → good (init.map pg ++ pg last :: R) = true →
    (good (pg last :: R) = true → good (t :: T) = true) →
    good (init.map (fun m => (2, m)) ++ t :: T) = true
  | [], _, _, _, _, _, h, hT => hT h
  | [m], last, R, t, T, ht, h, hT => by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, good_cons2,
      tailFree_solid (pg m) (pg last) R (by simp [solid, pg]), Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, good_cons2, Bool.or_eq_true,
      Bool.and_eq_true]
    refine Or.inr ⟨?_, hT h2⟩
    simp [pairOK, pg] at h1; simp [pairOK, ht]; omega
  | m :: m' :: init, last, R, t, T, ht, h, hT => by
    have hs : solid (pg m') := by simp [solid, pg]
    simp only [List.map_cons, List.cons_append, good_cons2, tailFree_solid (pg m) (pg m') _ hs,
      Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := good_pass (m' :: init) last R t T ht (by simpa using h2) hT
    simp only [List.map_cons, List.cons_append, good_cons2, Bool.or_eq_true, Bool.and_eq_true] at ih ⊢
    refine Or.inr ⟨?_, ih⟩
    simp [pairOK, pg] at h1; simp [pairOK]; omega

/-! ## Through `norm` -/

/-- `(0,0), (0,0), (1,n)` never occurs in a good list. -/
theorem not_good_zz1 (n : Nat) (G : List (Nat × Nat)) : good ((0, 0) :: (0, 0) :: (1, n) :: G) = false := by
  rcases G with _ | ⟨c, G⟩ <;> simp [good, tailFree, pairOK]

/-- The merge of `norm`'s third case keeps a list good. -/
theorem good_merge3 (m n : Nat) (G : List (Nat × Nat)) (h : good (pg m :: (0, 0) :: (1, n) :: G) = true) :
    good (pg (m + 1 + n) :: G) = true := by
  have hs : tailFree (pg m :: (0, 0) :: (1, n) :: G) = false := by
    rcases G with _ | ⟨c, G⟩ <;> simp [tailFree]
  rw [good_cons2, hs, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp [pairOK, pg] at h1
  rcases G with _ | ⟨c, G⟩
  · rfl
  · have h3 : good ((1, n) :: c :: G) = true := by
      rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h2
      rcases h2 with h2 | ⟨_, h2⟩
      · rcases G with _ | ⟨c', G⟩ <;> simp [tailFree] at h2
      · exact h2
    rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h3
    rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true]
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact Or.inl (by rw [tailFree_head]; exact h3)
    · refine Or.inr ⟨?_, h4⟩
      simp [pairOK, pg] at h3 ⊢; omega

theorem rev_cons_map (m : Nat) (racc : List Nat) :
    (m :: racc).reverse.map pg = racc.reverse.map pg ++ [pg m] := by simp

/-- The front-merge pattern that `norm` handles itself. -/
def fm0 : List (Nat × Nat) → Bool
  | (0, 0) :: (1, _) :: _ => true
  | _ => false

theorem digOK_cons (a : Nat × Nat) (l : List (Nat × Nat)) : digOK (a :: l) = (decide (a.1 ≤ 2) && digOK l) := rfl

/-- Groups once passed stay passed. -/
theorem norm_ms_ne (n0 : Nat) (racc : List Nat) (G : List (Nat × Nat)) (h : racc ≠ []) :
    (norm n0 racc G).2.1 ≠ [] := by
  fun_induction norm n0 racc G with
  | case1 n0 racc m G ih => exact ih (by simp)
  | case2 n0 n G ih => exact absurd rfl h
  | case3 n0 m racc n G ih => exact ih (by simp)
  | case4 n0 racc n G ih => exact ih (by simp)
  | case5 n0 racc G _ _ _ _ => simpa using h

/-- What `norm` keeps, when the first step is not a front merge. -/
theorem norm_inv (n0 : Nat) (racc : List Nat) (G : List (Nat × Nat))
    (hg : good (racc.reverse.map pg ++ G) = true) (hd : digOK G = true)
    (hf : racc = [] → frontOK n0 G = true ∧ fm0 G = false) (hn : racc ≠ [] → n0 % 3 = 1) :
    (norm n0 racc G).1 = n0 ∧ good ((norm n0 racc G).2.1.map pg ++ (norm n0 racc G).2.2) = true ∧
    digOK (norm n0 racc G).2.2 = true ∧ ((norm n0 racc G).2.1 ≠ [] → n0 % 3 = 1) ∧
    ((norm n0 racc G).2.1 = [] → racc = [] ∧ (norm n0 racc G).2.2 = G) := by
  fun_induction norm n0 racc G with
  | case1 n0 racc m G ih =>
    have := ih (by rw [rev_cons_map]; simpa [pg] using hg) (by simp [digOK_cons] at hd; exact hd)
      (fun h => by cases h) (fun _ => by
        rcases racc with _ | ⟨r, racc⟩
        · have := (hf rfl).1; simp [frontOK, allEmpty] at this; omega
        · exact hn (by simp))
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun h => absurd h (norm_ms_ne _ _ _ (by simp))⟩
  | case2 n0 n G ih =>
    exact absurd (hf rfl).2 (by simp [fm0])
  | case3 n0 m racc n G ih =>
    have hg' : good (((m + 1 + n) :: racc).reverse.map pg ++ G) = true := by
      rw [rev_cons_map, List.append_assoc]
      rw [rev_cons_map, List.append_assoc] at hg
      exact good_replace _ (pg m) _ (pg (m + 1 + n)) G (by simp [solid, pg]) rfl hg (good_merge3 m n G)
    have := ih hg' (by simp [digOK_cons] at hd; exact hd) (fun h => by cases h) (fun _ => hn (by simp))
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun h => absurd h (norm_ms_ne _ _ _ (by simp))⟩
  | case4 n0 racc n G ih =>
    have := good_suffix _ hg
    rw [not_good_zz1] at this; cases this
  | case5 n0 racc G h1 h2 h3 h4 =>
    refine ⟨rfl, by simpa using hg, hd, fun h => hn (by simpa using h), fun h => ⟨by simpa using h, rfl⟩⟩

/-! ## The outcomes of `term` -/

theorem pg_fun : (fun m => ((0 : Nat), m + 1)) = pg := rfl

theorem digOK_append (a b : List (Nat × Nat)) : digOK (a ++ b) = (digOK a && digOK b) := by
  simp [digOK, List.all_append]

theorem digOK_map_pg (A : List Nat) : digOK (A.map pg) = true := by simp [digOK, pg]

theorem digOK_map_two (A : List Nat) : digOK (A.map (fun m => (2, m))) = true := by simp [digOK]

/-- A list `A.map pg ++ t :: T` starts with a group of digit 0 when `t` does. -/
theorem head_pg (A : List Nat) (t : Nat × Nat) (T : List (Nat × Nat)) (ht : t.1 = 0) :
    ∃ b l, A.map pg ++ t :: T = b :: l ∧ b.1 = 0 := by
  rcases A with _ | ⟨a, A⟩
  · exact ⟨t, T, rfl, ht⟩
  · exact ⟨pg a, A.map pg ++ t :: T, rfl, rfl⟩

theorem head_two (A : List Nat) (t : Nat × Nat) (T : List (Nat × Nat)) (ht : t.1 = 2) :
    ∃ b l, A.map (fun m => (2, m)) ++ t :: T = b :: l ∧ b.1 = 2 := by
  rcases A with _ | ⟨a, A⟩
  · exact ⟨t, T, rfl, ht⟩
  · exact ⟨(2, a), A.map (fun m => (2, m)) ++ t :: T, rfl, rfl⟩

theorem frontOK_two (n0 : Nat) (A : List Nat) (t : Nat × Nat) (T : List (Nat × Nat)) (ht : t.1 = 2)
    (hn : n0 % 3 = 1) : frontOK (n0 + 1) (A.map (fun m => (2, m)) ++ t :: T) = true := by
  obtain ⟨b, l, e, hb⟩ := head_two A t T ht
  rw [e]; obtain ⟨d, n⟩ := b; simp at hb; subst hb; simp [frontOK]; omega

/-- End of a round with passed groups `A ++ [k]`. -/
theorem out_round (n0 k : Nat) (A : List Nat) (hg : good (A.map pg ++ [pg k]) = true) (hn : n0 % 3 = 1) :
    goodF 0 ((1, n0 + 1) :: A.map pg ++ [(0, k), (0, 0)]) = true := by
  have h1 : good (A.map pg ++ [(0, k), (0, 0)]) = true :=
    good_replace (A.map pg) (pg k) [] (0, k) [(0, 0)] (by simp [solid, pg]) rfl hg (fun _ => by simp [good, tailFree])
  obtain ⟨b, l, e, hb⟩ := head_pg A (0, k) [(0, 0)] rfl
  simp only [goodF, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.cons_append, e, good_cons2, Bool.or_eq_true, Bool.and_eq_true]
    rw [e] at h1
    refine Or.inr ⟨?_, h1⟩
    obtain ⟨d, n⟩ := b; simp at hb; subst hb; simp [pairOK]; omega
  · rw [List.cons_append, digOK_cons, digOK_append, digOK_map_pg]; simp [digOK]
  · simp [frontOK]

/-- A decrement that leaves `(0,0), (1,n')` behind passed groups `A ++ [last]`: the merge. -/
theorem out_merge (n0 last n' : Nat) (A : List Nat) (rest : List (Nat × Nat))
    (hg : good (A.map pg ++ pg last :: (1, 0) :: (1, n') :: rest) = true)
    (hd : digOK ((1, 0) :: (1, n') :: rest) = true) (hn : n0 % 3 = 1) :
    goodF (n0 + 1) (A.map (fun m => (2, m)) ++ (2, last + 1 + n') :: rest) = true := by
  simp only [goodF, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, frontOK_two n0 A _ rest rfl hn⟩
  · refine good_pass A last _ _ rest rfl hg (fun h => ?_)
    have hs : tailFree (pg last :: (1, 0) :: (1, n') :: rest) = false := by
      rcases rest with _ | ⟨c, rest⟩ <;> simp [tailFree]
    rw [good_cons2, hs, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp [pairOK, pg] at h1
    rcases rest with _ | ⟨c, rest⟩
    · rfl
    · have h3 : good ((1, n') :: c :: rest) = true := by
        rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h2
        rcases h2 with h2 | ⟨_, h2⟩
        · rcases rest with _ | ⟨c', rest⟩ <;> simp [tailFree] at h2
        · exact h2
      rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h3
      rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true]
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact Or.inl (by rw [tailFree_head]; exact h3)
      · refine Or.inr ⟨?_, h4⟩
        simp [pairOK] at h3 ⊢; omega
  · rw [digOK_append, digOK_map_two]; simp [digOK] at hd ⊢; exact hd

/-- `(e+1, n) :: rest` becomes `(e, n) :: rest`. -/
theorem good_dec (e n : Nat) (rest : List (Nat × Nat)) (h : good ((e + 1, n) :: rest) = true) :
    good ((e, n) :: rest) = true := by
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  · rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (by rw [tailFree_head]; exact h)
    · exact Or.inr ⟨by simpa [pairOK] using h1, h2⟩

/-- A decrement of the first group. -/
theorem out_dec0 (n0 e n : Nat) (rest : List (Nat × Nat)) (h : goodF n0 ((e + 1, n) :: rest) = true) :
    goodF (n0 + 1) ((e, n) :: rest) = true := by
  simp only [goodF, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨good_dec e n rest h1, ?_⟩, ?_⟩
  · simp [digOK_cons] at h2 ⊢; exact ⟨by omega, h2.2⟩
  · simp only [frontOK, Bool.or_eq_true, beq_iff_eq] at h3 ⊢
    rcases h3 with h3 | h3
    · left; omega
    · right; simpa [allEmpty] using h3

/-- A decrement behind passed groups `A ++ [last]`, without a merge. -/
theorem out_dec (n0 last e n : Nat) (A : List Nat) (rest : List (Nat × Nat))
    (hg : good (A.map pg ++ pg last :: (e + 1, n) :: rest) = true)
    (hd : digOK ((e + 1, n) :: rest) = true) (hn : n0 % 3 = 1) :
    goodF (n0 + 1) (A.map (fun m => (2, m)) ++ (2, last) :: (e, n) :: rest) = true := by
  simp only [goodF, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, frontOK_two n0 A _ _ rfl hn⟩
  · refine good_pass A last _ _ _ rfl hg (fun h => ?_)
    rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [good_cons2, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨h1, h2⟩
    · left
      rcases rest with _ | ⟨⟨cd, cn⟩, rest⟩
      · simp [tailFree] at h ⊢; omega
      · rcases rest with _ | ⟨c', rest⟩ <;> simp [tailFree] at h ⊢
    · exact Or.inr ⟨by simp [pairOK, pg] at h1 ⊢; omega, good_dec e n rest h2⟩
  · rw [digOK_append, digOK_map_two]; simp [digOK] at hd ⊢; exact ⟨by omega, hd.2⟩

/-- The borrow runs off into empty groups behind passed groups `A ++ [last]`; `T` is what is left at the end. -/
theorem out_empty (n0 last : Nat) (A : List Nat) (R T : List (Nat × Nat))
    (hg : good (A.map pg ++ pg last :: R) = true) (hT : good ((2, last) :: T) = true) (hd : digOK T = true)
    (hn : n0 % 3 = 1) :
    goodF (n0 + 1) (A.map (fun m => (2, m)) ++ (2, last) :: T) = true := by
  simp only [goodF, Bool.and_eq_true]
  refine ⟨⟨good_pass A last R _ T rfl hg (fun _ => hT), ?_⟩, frontOK_two n0 A _ _ rfl hn⟩
  rw [digOK_append, digOK_map_two]; simp [digOK_cons, hd]

/-! ## One bounce -/

theorem not_good_z2 (e n : Nat) (rest : List (Nat × Nat)) (hd : e + 2 ≤ 2) :
    good ((0, 0) :: (e + 2, n) :: rest) = false := by
  obtain rfl : e = 0 := by omega
  rcases rest with _ | ⟨c, rest⟩
  · simp [good, tailFree, pairOK]
  · rcases rest with _ | ⟨c', rest⟩ <;> simp [good, tailFree, pairOK]

theorem ms_split {ms : List Nat} {k : Nat} {rinit : List Nat} (h : ms.reverse = k :: rinit) :
    ms = rinit.reverse ++ [k] := by
  rw [← List.reverse_reverse ms, h]; simp

-- The cases of `term` that are not reached from a good list: a halt, `stuck`, or a list that is not good.
set_option hygiene false in
macro "bad" : tactic => `(tactic| first
  | (simp [term] at h; done)
  | (exfalso; simp [good, tailFree, pairOK] at hgN; done)
  | (exfalso; rcases rest with _ | ⟨_, _⟩ <;> simp [good, tailFree, pairOK] at hgN <;>
      simp [digOK] at hdN <;> omega)
  | (exfalso; have := good_suffix _ hgA; simp [good, tailFree, pairOK] at this; done)
  | (exfalso; have := good_suffix _ hgA; rcases rest with _ | ⟨_, _⟩ <;> simp [good, tailFree, pairOK] at this <;>
      simp [digOK] at hdN <;> omega))

/-- **One bounce keeps the invariant**, unless the first group merges into the front block. -/
theorem goodF_step (n0 : Nat) (G : List (Nat × Nat)) (n0' : Nat) (G' : List (Nat × Nat))
    (hg : goodF n0 G = true) (hm : frontMerge G = false) (h : bounceM n0 G = .next n0' G') :
    goodF n0' G' = true := by
  have hg0 := hg
  simp only [goodF, Bool.and_eq_true] at hg
  obtain ⟨⟨hgood, hdig⟩, hfront⟩ := hg
  have hfm0 : fm0 G = false := by
    unfold fm0; split
    · simp [frontMerge] at hm
    · rfl
  obtain ⟨e1, hgN, hdN, hnN, hmsN⟩ :=
    norm_inv n0 [] G (by simpa using hgood) hdig (fun _ => ⟨hfront, hfm0⟩) (fun h => absurd rfl h)
  have hs := norm_shape n0 [] G
  unfold bounceM at h
  rw [e1] at h
  generalize (norm n0 [] G).2.1 = ms at *
  generalize (norm n0 [] G).2.2 = r at *
  rcases r with _ | ⟨⟨d, n⟩, rest⟩
  · -- the end of a round
    rcases hrev : ms.reverse with _ | ⟨k, rinit⟩
    · simp only [term, hrev, Res.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [goodF, good, tailFree, digOK, frontOK]
    · simp only [term, hrev, Res.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hms := ms_split hrev
      have hn := hnN (by rw [hms]; simp)
      subst hms
      rw [pg_fun]
      exact out_round n0 k rinit.reverse (by simpa using hgN) hn
  · rcases d with _ | e
    · rcases n with _ | j
      · -- the borrow meets an empty group
        rcases hrev : ms.reverse with _ | ⟨last, rinit⟩
        · -- no passed groups: the list itself starts with the empty group
          have hms : ms = [] := by simpa using hrev
          obtain ⟨-, hrG⟩ := hmsN hms
          subst hms
          rcases rest with _ | ⟨⟨d2, n2⟩, rest⟩
          · simp only [term, List.map_nil, Res.next.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; rfl
          · rcases d2 with _ | _ | e2
            · rcases n2 with _ | j2
              · rcases rest with _ | ⟨⟨d3, n3⟩, rest⟩
                · simp only [term, List.map_nil, List.nil_append, Res.next.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp [goodF, good, tailFree, digOK, frontOK, allEmpty]
                · rcases d3 with _ | _ | e3
                  · rcases n3 with _ | j3
                    · rcases rest with _ | ⟨c, rest⟩
                      · simp only [term, List.map_nil, List.nil_append, Res.next.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        simp [goodF, good, tailFree, digOK, frontOK, allEmpty]
                      · bad
                    · bad
                  · bad
                  · bad
              · bad
            · bad
            · exfalso
              have := not_good_z2 e2 n2 rest (by simp [digOK] at hdN; omega)
              simp at hgN; rw [this] at hgN; cases hgN
        · have hms := ms_split hrev
          have hn := hnN (by rw [hms]; simp)
          subst hms
          have hgA : good (rinit.reverse.map pg ++ pg last :: (0, 0) :: rest) = true := by simpa using hgN
          rcases rest with _ | ⟨⟨d2, n2⟩, rest⟩
          · simp only [term, Res.next.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simpa using out_empty n0 last rinit.reverse _ [] hgA rfl rfl hn
          · rcases d2 with _ | _ | e2
            · rcases n2 with _ | j2
              · rcases rest with _ | ⟨⟨d3, n3⟩, rest⟩
                · simp only [term, Res.next.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simpa using out_empty n0 last rinit.reverse _ [(0, 0), (0, 0)] hgA
                    (by simp [good, tailFree]) rfl hn
                · rcases d3 with _ | _ | e3
                  · rcases n3 with _ | j3
                    · rcases rest with _ | ⟨c, rest⟩
                      · simp only [term, Res.next.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        simpa using out_empty n0 last rinit.reverse _ [(1, 0)] hgA
                          (by simp [good, tailFree]) rfl hn
                      · bad
                    · bad
                  · bad
                  · bad
              · bad
            · bad
            · exfalso
              have := not_good_z2 e2 n2 rest (by simp [digOK] at hdN; omega)
              have h2 := good_suffix _ hgA
              have h3 := good_tail h2; rw [this] at h3; cases h3
      · exact absurd rfl (hs.1 j rest)
    · -- a decrement
      simp only [term, Res.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      by_cases hmg : e = 0 ∧ n = 0 ∧ ∃ n' rest', rest = (1, n') :: rest'
      · -- the merge
        obtain ⟨rfl, rfl, n', rest', rfl⟩ := hmg
        rcases hrev : ms.reverse with _ | ⟨last, rinit⟩
        · have hms : ms = [] := by simpa using hrev
          obtain ⟨-, hrG⟩ := hmsN hms
          rw [← hrG] at hm; simp [frontMerge] at hm
        · simp only [afterDec, hrev]
          have hms := ms_split hrev
          have hn := hnN (by rw [hms]; simp)
          subst hms
          simpa using out_merge n0 last n' rinit.reverse rest' (by simpa using hgN) hdN hn
      · have hA : afterDec (n0 + 1) ms (e, n) rest = (n0 + 1, ms.map (fun m => (2, m)) ++ (e, n) :: rest) := by
          unfold afterDec
          split
          · rename_i heq2
            simp only [Prod.mk.injEq] at heq2
            exact absurd ⟨heq2.1, heq2.2, _, _, rfl⟩ hmg
          · rfl
        rw [hA]
        rcases hrev : ms.reverse with _ | ⟨last, rinit⟩
        · have hms : ms = [] := by simpa using hrev
          obtain ⟨-, hrG⟩ := hmsN hms
          subst hms; subst hrG
          simpa using out_dec0 n0 e n rest hg0
        · have hms := ms_split hrev
          have hn := hnN (by rw [hms]; simp)
          subst hms
          simpa using out_dec n0 last e n rinit.reverse rest (by simpa using hgN) hdN hn

/-! ## The run -/

/-- **A halt needs a front merge.**  If the run of the model from a state with `goodF` halts, then some state on
the way, before the halt, is about to merge its first group into the front block. -/
theorem halt_needs_front_merge : ∀ (k n0 : Nat) (G : List (Nat × Nat)), goodF n0 G = true →
    runM k (.next n0 G) = .halt →
    ∃ j < k, ∃ n1 G1, runM j (.next n0 G) = .next n1 G1 ∧ frontMerge G1 = true
  | 0, _, _, _, h => by simp [runM] at h
  | k + 1, n0, G, hg, h => by
    cases hm : frontMerge G
    · simp only [runM] at h
      cases hb : bounceM n0 G with
      | next n0' G' =>
        rw [hb] at h
        obtain ⟨j, hj, n1, G1, e, hf⟩ :=
          halt_needs_front_merge k n0' G' (goodF_step n0 G n0' G' hg hm hb) h
        exact ⟨j + 1, by omega, n1, G1, by simp only [runM, hb]; exact e, hf⟩
      | halt =>
        simp only [goodF, Bool.and_eq_true] at hg
        exact absurd hb (good_not_halt n0 hg.1.1)
      | stuck => exact absurd hb (bounceM_ne_stuck n0 G)
    · exact ⟨0, by omega, n0, G, rfl, hm⟩

/-- The state the machine reaches from blank tape at step 403 satisfies the invariant. -/
theorem start_goodF : goodF 0 [(1, 5), (0, 0)] = true := by decide

/-- **The machine halts from blank tape only after a front merge**: then the model's run from `(0; (1,5), (0,0))`
reaches, before its halt, a state whose first group is about to merge into the front block. -/
theorem halts_needs_front_merge (h : HaltsFromBlank) :
    ∃ j n1 G1, runM j (.next 0 [(1, 5), (0, 0)]) = .next n1 G1 ∧ frontMerge G1 = true := by
  obtain ⟨k, hk⟩ := halts_iff_model.mp h
  obtain ⟨j, -, n1, G1, e, hf⟩ := halt_needs_front_merge k 0 _ start_goodF hk
  exact ⟨j, n1, G1, e, hf⟩

end H40361

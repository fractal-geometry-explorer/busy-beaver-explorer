import Code
import Laws

/-!
# How often a cluster ends in `3.3`

A `3.3` right before a W is the one end of a cluster that does not double what the groups can take (`Laws.size_grow`, `Cost.sl`).
In the code of the tape it is the letter P (2) right before the letter W (0).  `tau` writes that pair at most once for each a, d or F
(`2.5`, `4.3`, `3.6`) of the old tape (`ends_tau`), and never on a tape without them.  So after a round at most that many clusters of the
part that `tau` writes end in `3.3` (`ends_few`), and all of them come from digits.
-/

namespace U89727.Ends

open TM U89727 GroupPot ReadCert Grow Runs Code

/-- The pairs P W in `c :: w`. -/
def pw : Nat → List Nat → Nat
  | _, [] => 0
  | c, x :: w => (if c = 2 ∧ x = 0 then 1 else 0) + pw x w

/-- The a's, d's and F's. -/
def adF (T : List Grp) : Nat := T.countP fun t => t = (2, 5) ∨ t = (4, 3) ∨ t = (3, 6)

/-- What may still come, from the state `l` of `tau` after the letter `c`. -/
def phi (l c : Nat) : Nat := if l = 0 ∨ l = 5 ∨ ((l = 1 ∨ l = 2) ∧ c = 2) then 1 else 0

def okS (l c : Nat) (t : Grp) : Bool :=
  let r := sC l t
  decide (r.1 < 6) && match (r.2 : List Nat) with
  | [] => decide (phi r.1 c ≤ phi l c + adF [t])
  | [x] => decide (x < 3) && decide ((if c = 2 ∧ x = 0 then 1 else 0) + phi r.1 x ≤ phi l c + adF [t])
  | _ => false

theorem all_S : ((List.range 6).all fun l => (List.range 3).all fun c => toks.all fun t => okS l c t) = true := by decide

theorem wr_cons (l : Nat) (t : Grp) (T : List Grp) : wr l (t :: T) = @HAppend.hAppend (List Nat) (List Nat) (List Nat) _ (sC l t).2 (wr (sC l t).1 T) := rfl

theorem ends_wr : ∀ (T : List Grp) (l c : Nat), Grow.Good T → l < 6 → c < 3 → pw c (wr l T) ≤ phi l c + adF T
  | [], l, c, _, _, _ => by show pw c [] ≤ _; simp [pw]
  | t :: T, l, c, hG, hl, hc => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_S l (List.mem_range.mpr hl)) c (List.mem_range.mpr hc)) t
      (hG t List.mem_cons_self)
    have hG' : Grow.Good T := fun x hx => hG x (List.mem_cons_of_mem _ hx)
    have hd : adF (t :: T) = adF [t] + adF T := by simp only [adF, List.countP_cons, List.countP_nil]; omega
    rw [wr_cons, hd]
    simp only [okS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i e
      rw [e]
      have := ends_wr T _ c hG' h1 hc
      simp only [decide_eq_true_eq] at h2
      simp only [List.nil_append]; omega
    · rename_i x e
      rw [e]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ends_wr T _ x hG' h1 h2.1
      simp only [List.cons_append, List.nil_append, pw]; omega
    · cases h2

/-- **`tau` writes P right before W at most once for each a, d or F.** -/
theorem ends_tau (T : List Grp) (hG : Grow.Good T) : pw 0 (tau T) ≤ adF T := by
  have := ends_wr T 1 0 hG (by omega) (by omega)
  simpa [tau, phi] using this

/-! ## In the groups -/

/-- The letter of a token. -/
def lt (t : Grp) : Nat := (t.1 + t.2 - 1) % 3

theorem code_toks (q : Nat) : ∀ T : List Grp, Grow.Good T → code (T.reverse ++ [(1, q)]) = T.map lt := by
  have h : ∀ T : List Grp, Grow.Good T → em (T ++ [(1, q)]) 0 = (T.reverse.map lt, 0) := by
    intro T
    induction T with
    | nil => intro _; simp [em]
    | cons t T ih =>
      intro hG
      have ht : ¬ t.1 ≤ 1 ∧ ¬ t.2 = 1 := by
        have := List.all_eq_true.mp (show toks.all (fun t => decide (¬ t.1 ≤ 1 ∧ ¬ t.2 = 1)) = true by decide) t (hG t List.mem_cons_self)
        simpa using this
      simp only [List.cons_append, em, ht.1, ht.2, ite_false, ih fun x hx => hG x (List.mem_cons_of_mem _ hx)]
      simp [lt]
  intro T hG
  rw [code, h _ fun x hx => hG x (List.mem_reverse.mp hx)]; simp

theorem pw_append : ∀ (u v : List Nat) (c : Nat), pw c u ≤ pw c (u ++ v)
  | [], _, _ => by simp [pw]
  | x :: u, v, c => by simp only [List.cons_append, pw]; have := pw_append u v x; omega

/-- The clusters that end in `3.3`, from the class `l`, are pairs P W of the letters. -/
theorem bd_pw : ∀ (T : List Grp) (l c : Nat), Grow.Good T → (l = 3 → c = 2) → Laws.cou Laws.bd l T ≤ pw c (T.map lt)
  | [], _, _, _, _ => by simp [Laws.cou, pw]
  | t :: T, l, c, hG, h => by
    have ih := bd_pw T (Laws.nxt l t) (lt t) (fun x hx => hG x (List.mem_cons_of_mem _ hx)) (by
      unfold Laws.nxt
      split
      · split <;> omega
      · split
        · rename_i h; intro _; rw [h]; rfl
        · omega)
    simp only [Laws.cou, List.map_cons, pw, Int.natCast_add]
    have : Laws.bd l t ≤ ((if c = 2 ∧ lt t = 0 then 1 else 0 : Nat) : Int) := by
      unfold Laws.bd
      split
      · rename_i h1
        rw [ite_eq_left ⟨h h1.2, by rw [h1.1]; rfl⟩]; decide
      · exact Int.natCast_nonneg _
    omega

/-- **Few clusters end in `3.3`.** At the next overflow let the groups be `1.q` and the tokens `T'`, the old tape used up.  Then `T'` begins
with a part `A` that `tau` has written (all of `T'`, or all of `tau T`), and at most as many clusters of `A` end in `3.3` as there are
a's, d's and F's in the old tape `T`. -/
theorem ends_few (T : List Grp) (hG : Grow.Good T) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) (T' : List Grp) (q : Nat) (hf : f.gs = T'.reverse ++ [(1, q)]) (hG' : Grow.Good T') :
    Laws.Unread f ∨ ∃ A B, T' = A ++ B ∧ (B = [] ∨ A.map lt = tau T) ∧ Laws.cou Laws.bd 0 A ≤ adF T := by
  have hb := ends_tau T hG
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

end U89727.Ends

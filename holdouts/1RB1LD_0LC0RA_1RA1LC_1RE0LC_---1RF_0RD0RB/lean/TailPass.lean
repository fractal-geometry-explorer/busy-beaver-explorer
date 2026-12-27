import TailRules
import TailSearch

/-! One whole pass: from the turn at an empty run to the right and back, is the function `rd` of `TailSearch.lean` on run lengths. -/

namespace H726.Tail

open TM

/-- `Leads c c'`: whenever the run gets to `c` (with no short end since step 300000), it gets to `c'` the same way. -/
def Leads (c c' : Config) : Prop := ∀ t, Good t c → ∃ t', t ≤ t' ∧ Good t' c'

theorem Leads.refl (c : Config) : Leads c c := fun t h => ⟨t, Nat.le_refl _, h⟩
theorem Leads.trans {a b c : Config} (h : Leads a b) (h' : Leads b c) : Leads a c := by
  intro t ht
  obtain ⟨u, h1, h2⟩ := h t ht
  obtain ⟨v, h3, h4⟩ := h' u h2
  exact ⟨v, by omega, h4⟩
theorem Leads.of {k : Nat} {c c' : Config} (hs : steps k c = some c') (hf : Far (12 + k) c) : Leads c c' :=
  fun t h => ⟨t + k, by omega, h.run hs hf⟩

/-- A row of `n` runs of length 1: the regular tail. -/
abbrev ones (n : Nat) : List Nat := List.replicate n 1

/-! ### The turn at the right end, by evaluation on words -/

/-- A situation written with words: left of the head (then anything), from the head to the right (then blank), state. -/
structure W where
  l : List Bool
  r : List Bool
  st : St
  deriving DecidableEq

def W.cfg (w : W) (Y : Tape) : Config := ⟨app w.l Y, app w.r blank, w.st⟩

/-- One blank cell is made visible at the end of an empty word. -/
def pad : List Bool → List Bool
  | [] => [false]
  | r => r

def W.step (w : W) : Option W :=
  let r := pad w.r
  match r, trans w.st (r.headD false) with
  | _ :: r, some (b, .R, s) => some ⟨b :: w.l, r, s⟩
  | _ :: r, some (b, .L, s) => match w.l with
    | [] => none
    | x :: l => some ⟨l, x :: b :: r, s⟩
  | _, _ => none

/-- Certainly no short end. -/
def W.ok (w : W) : Bool :=
  let r := pad w.r
  (r.drop 13).any id || turns.any fun e => decide (w.st = e.st) && r.headD false == e.h && e.far.isPrefixOf w.l &&
    e.near.isPrefixOf r.tail && (r.tail.drop e.near.length).all (! ·)

def W.run : Nat → W → Option W
  | 0, w => some w
  | n + 1, w => if w.ok then (match w.step with | some w' => W.run n w' | none => none) else none

theorem app_falses : ∀ (w : List Bool), w.all (! ·) = true → app w blank = blank
  | [], _ => rfl
  | b :: w, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, app_falses w (by simpa using h.2), h.1]; exact cons_false_blank

theorem norm_r (r : List Bool) : app (pad r) blank = app r blank := by
  cases r
  · exact cons_false_blank
  · rfl

theorem W.step_cfg {w w' : W} (Y : Tape) (h : w.step = some w') : H726.step (w.cfg Y) = some (w'.cfg Y) := by
  obtain ⟨l, r, s⟩ := w
  have key : ∀ (b : Bool) (r : List Bool), W.step ⟨l, b :: r, s⟩ = some w' → H726.step (W.cfg ⟨l, b :: r, s⟩ Y) = some (w'.cfg Y) := by
    intro b r h
    simp only [W.step] at h
    simp only [H726.step, TM.step, W.cfg, app_cons, cons_zero]
    split at h
    · rename_i e1 e2; cases e1; cases h; rw [show trans s b = _ from e2]; rfl
    · rename_i e1 e2; cases e1
      cases l with
      | nil => simp at h
      | cons x l => cases h; rw [show trans s b = _ from e2]; rfl
    · cases h
  cases r with
  | cons b r => exact key b r h
  | nil =>
    have := key false [] h
    rwa [show W.cfg ⟨l, [false], s⟩ Y = W.cfg ⟨l, [], s⟩ Y by simp only [W.cfg]; rw [show app [false] blank = app [] blank from cons_false_blank]] at this

theorem prefix_app {v w : List Bool} (h : v.isPrefixOf w = true) (Y : Tape) : app w Y = app v (app (w.drop v.length) Y) := by
  obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  rw [app_app, List.drop_left]

theorem any_true_app : ∀ (r : List Bool) (k : Nat), (r.drop k).any id = true → ∃ i, k ≤ i ∧ app r blank i = true
  | [], k, h => by simp at h
  | b :: r, 0, h => by
    cases b with
    | true => exact ⟨0, by omega, rfl⟩
    | false =>
      obtain ⟨i, _, h2⟩ := any_true_app r 0 (by simpa using h)
      exact ⟨i + 1, by omega, h2⟩
  | b :: r, k + 1, h => by
    obtain ⟨i, h1, h2⟩ := any_true_app r k (by simpa using h)
    exact ⟨i + 1, by omega, h2⟩

theorem W.ok_cfg {w : W} (Y : Tape) (h : w.ok = true) : ¬ ShortEnd (w.cfg Y) := by
  obtain ⟨l, r, s⟩ := w
  simp only [W.ok, Bool.or_eq_true] at h
  have hr : app (pad r) blank = app r blank := norm_r r
  generalize pad r = r' at h hr
  rcases h with h | h
  · obtain ⟨i, h1, h2⟩ := any_true_app r' 13 h
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact Far.not_short ⟨i, by omega, by show app r blank _ = _; rw [← hr]; exact h2⟩
  · rintro ⟨-, h3⟩
    apply h3
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨e, he, h1, ?_, ⟨_, prefix_app h4 Y⟩, ?_⟩
    · show app r blank 0 = _
      rw [← hr, ← h2]; cases r' <;> rfl
    · show TM.tail (app r blank) = _
      rw [← hr, show TM.tail (app r' blank) = app r'.tail blank by cases r' <;> rfl, prefix_app h5, app_falses _ h6]

theorem W.run_leads (Y : Tape) : ∀ {n : Nat} {w w' : W}, W.run n w = some w' → Leads (w.cfg Y) (w'.cfg Y)
  | 0, w, w', h => by cases h; exact Leads.refl _
  | n + 1, w, w', h => by
    simp only [W.run] at h
    split at h
    · rename_i hok
      split at h
      · rename_i v hv
        intro t ht
        obtain ⟨t', h1, h2⟩ := W.run_leads Y h (t + 1) (ht.one (W.ok_cfg Y hok) (W.step_cfg Y hv))
        exact ⟨t', by omega, h2⟩
      · cases h
    · cases h

/-- `(10)^n` as a word. -/
def tens : Nat → List Bool
  | 0 => []
  | n + 1 => true :: false :: tens n

theorem enc_ones : ∀ (n : Nat) (ls : List Nat), enc (ones n ++ ls) = app (tens n) (enc ls)
  | 0, _ => rfl
  | n + 1, ls => by
    show cons true (cons false (enc (ones n ++ ls))) = _
    rw [enc_ones n ls]; rfl

theorem corner_checked : W.run 75 ⟨true :: false :: tens 12, tens 9, .B⟩ = some ⟨false :: tens 7, true :: false :: tens 14, .C⟩ := by
  native_decide

theorem corner (ls : List Nat) : Leads (BB 1 (ones 12 ++ ls) (ones 9)) (CC (ones 8 ++ ls) (ones 14)) := by
  have h := W.run_leads (enc ls) corner_checked
  have e1 : BB 1 (ones 12 ++ ls) (ones 9) = W.cfg ⟨true :: false :: tens 12, tens 9, .B⟩ (enc ls) := by
    show Cfg.mk (cons true (cons false (enc (ones 12 ++ ls)))) (enc (ones 9)) St.B = _
    rw [enc_ones, show enc (ones 9) = app (tens 9) blank by have := enc_ones 9 []; rwa [List.append_nil] at this]; rfl
  have e2 : CC (ones 8 ++ ls) (ones 14) = W.cfg ⟨false :: tens 7, true :: false :: tens 14, .C⟩ (enc ls) := by
    show Cfg.mk (TM.tail (enc (ones 8 ++ ls))) (cons (enc (ones 8 ++ ls) 0) (cons false (enc (ones 14)))) St.C = _
    rw [enc_ones, show enc (ones 14) = app (tens 14) blank by have := enc_ones 14 []; rwa [List.append_nil] at this]; rfl
  rw [e1, e2]; exact h

/-! ### Walks -/

theorem replicate_snoc (k : Nat) (ls : List Nat) : ones k ++ 1 :: ls = ones (k + 1) ++ ls := by
  induction k with
  | zero => rfl
  | succ k ih => show 1 :: (ones k ++ 1 :: ls) = 1 :: (ones (k + 1) ++ ls); rw [ih]

/-- Left over nonempty runs of length at most 21, at least 21 runs away from the right end. -/
theorem walks : ∀ (xs ls qs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 21) → (∀ q ∈ qs, 1 ≤ q) → 20 ≤ qs.length →
    Leads (CC (xs ++ ls) qs) (CC ls (xs.reverse ++ qs))
  | [], ls, qs, _, _, _ => Leads.refl _
  | x :: xs, ls, qs, hx, hq, hn => by
    have h1 := hx x (by simp)
    obtain ⟨r, rfl⟩ : ∃ r, x = r + 1 := ⟨x - 1, by omega⟩
    have h2 := Leads.of (walk r (xs ++ ls) qs) (CC_far _ qs hq _ (by omega))
    have h3 := walks xs ls ((r + 1) :: qs) (fun y hy => hx y (by simp [hy]))
      (by intro q h; rcases List.mem_cons.1 h with rfl | h; · omega
          · exact hq q h) (by simp; omega)
    rw [List.reverse_cons, List.append_assoc]
    exact h2.trans h3

theorem walk_ones (k m : Nat) (ls : List Nat) (hm : 10 ≤ m) : Leads (CC (ones k ++ ls) (ones m)) (CC ls (ones (m + k))) := by
  induction k generalizing m with
  | zero => exact Leads.refl _
  | succ k ih =>
    have h1 : Leads (CC (1 :: (ones k ++ ls)) (ones m)) (CC (ones k ++ ls) (1 :: ones m)) :=
      Leads.of (walk 0 _ _) (CC_far _ _ (by intro q hq; rw [List.eq_of_mem_replicate hq]; omega) _ (by simp; omega))
    have h2 := ih (m + 1) (by omega)
    rw [show m + (k + 1) = m + 1 + k by omega]
    exact h1.trans h2

theorem read_ones (k n p : Nat) (ls : List Nat) (hn : 9 ≤ n) :
    Leads (BB p ls (ones (k + 1 + n))) (BB 1 (ones k ++ p :: ls) (ones n)) := by
  induction k generalizing p ls with
  | zero =>
    rw [show 0 + 1 + n = n + 1 by omega]
    exact Leads.of (read1 p ls (ones n)) (BB_far p ls [] (n + 1) _ (by omega))
  | succ k ih =>
    rw [show k + 1 + 1 + n = (k + 1 + n) + 1 by omega]
    have h1 : Leads (BB p ls (ones (k + 1 + n + 1))) (BB 1 (p :: ls) (ones (k + 1 + n))) :=
      Leads.of (read1 p ls (ones (k + 1 + n))) (BB_far p ls [] (k + 1 + n + 1) _ (by omega))
    have h2 := ih 1 (p :: ls)
    rw [replicate_snoc] at h2
    exact h1.trans h2

/-- Through the whole tail to the right end and back: the tail is as long as before. -/
theorem tail_turn (n p : Nat) (ls : List Nat) (hn : 22 ≤ n) : Leads (BB p ls (ones n)) (CC (p :: ls) (ones n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = (12 + k) + 1 + 9 := ⟨n - 22, by omega⟩
  have h1 := read_ones (12 + k) 9 p ls (by omega)
  have e : ones (12 + k) ++ p :: ls = ones 12 ++ (ones k ++ p :: ls) := by
    rw [← List.append_assoc, List.replicate_append_replicate]
  rw [e] at h1
  have h2 := corner (ones k ++ p :: ls)
  have h3 := walk_ones (8 + k) 14 (p :: ls) (by omega)
  rw [show ones (8 + k) ++ p :: ls = ones 8 ++ (ones k ++ p :: ls) by
    rw [← List.append_assoc, List.replicate_append_replicate]] at h3
  rw [show 14 + (8 + k) = 12 + k + 1 + 9 by omega] at h3
  exact (h1.trans h2).trans h3

/-! ### The whole pass -/

/-- Only the first run may be empty. -/
def Pos1 (qs : List Nat) : Prop := ∀ q ∈ qs.tail, 1 ≤ q

theorem rd_leads (n : Nat) (hn : 23 ≤ n) (p : Nat) (ls qs : List Nat) (h : Pos1 qs) :
    Leads (BB p ls (qs ++ ones n)) (CC (rd p ls qs).1 ((rd p ls qs).2.1 ++ ones (n - (rd p ls qs).2.2))) := by
  induction p, ls, qs using rd.induct with
  | case1 p ls => simp only [rd]; exact tail_turn n p ls (by omega)
  | case2 p ls qs => simp only [rd]; exact Leads.of (read0 p ls (qs ++ ones n)) (BB_far p ls (0 :: qs) n _ (by omega))
  | case3 p ls qs ih =>
    rw [rd]
    exact (Leads.of (read1 p ls (qs ++ ones n)) (BB_far p ls (1 :: qs) n _ (by omega))).trans
      (ih (fun q hq => h q (List.mem_of_mem_tail hq)))
  | case4 p ls =>
    simp only [rd]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (Leads.of (read2 p 0 ls (ones n)) (BB_far p ls [2] (n + 1) _ (by omega))).trans
      (Leads.of (read0 (p + 4) ls (ones n)) (BB_far (p + 4) ls [0] n _ (by omega)))
  | case5 p ls qs => exact absurd (h 0 (by simp)) (by omega)
  | case6 p ls r qs ih =>
    rw [rd]
    exact (Leads.of (read2 p r ls (qs ++ ones n)) (BB_far p ls (2 :: (r + 1) :: qs) n _ (by omega))).trans
      (ih (fun q hq => h q (List.mem_of_mem_tail (by simpa using hq))))
  | case7 p ls qs ih =>
    rw [rd]
    exact (Leads.of (read3 p ls (qs ++ ones n)) (BB_far p ls (3 :: qs) n _ (by omega))).trans
      (ih (fun q hq => h q (List.mem_of_mem_tail hq)))
  | case8 p ls r qs ih =>
    rw [rd]
    exact (Leads.of (read4 p r ls (qs ++ ones n)) (BB_far p ls ((r + 4) :: qs) n _ (by omega))).trans
      (ih (fun q hq => h q hq))

/-- What the rule writes does not depend on what is left of it, and the first run it closes is `p` plus a constant. -/
theorem rd_shape (qs : List Nat) : ∀ m, qs.sum + qs.length ≤ m → ∃ out a rest lost, ∀ p ls, rd p ls qs = (out ++ (p + a) :: ls, rest, lost) := by
  intro m
  induction m generalizing qs with
  | zero =>
    intro h
    match qs with
    | [] => exact ⟨[], 0, [], 0, fun p ls => by simp [rd]⟩
    | q :: qs => simp at h
  | succ m ih =>
    intro h
    match qs with
    | [] => exact ⟨[], 0, [], 0, fun p ls => by simp [rd]⟩
    | 0 :: qs => exact ⟨[], 0, qs, 0, fun p ls => by simp [rd]⟩
    | 1 :: qs =>
      obtain ⟨out, a, rest, lost, H⟩ := ih qs (by simp at h; omega)
      exact ⟨out ++ [1 + a], 0, rest, lost, fun p ls => by rw [rd, H]; simp⟩
    | [2] => exact ⟨[], 4, [], 1, fun p ls => by simp [rd]⟩
    | 2 :: 0 :: qs => exact ⟨[], 4, qs, 0, fun p ls => by simp [rd]⟩
    | 2 :: (r + 1) :: qs =>
      obtain ⟨out, a, rest, lost, H⟩ := ih (r :: qs) (by simp at h ⊢; omega)
      exact ⟨out, 4 + a, rest, lost, fun p ls => by rw [rd, H, Nat.add_assoc]⟩
    | 3 :: qs =>
      obtain ⟨out, a, rest, lost, H⟩ := ih qs (by simp at h ⊢; omega)
      exact ⟨out, 4 + a, rest, lost, fun p ls => by rw [rd, H, Nat.add_assoc]⟩
    | (r + 4) :: qs =>
      obtain ⟨out, a, rest, lost, H⟩ := ih ((r + 1) :: qs) (by simp at h ⊢; omega)
      exact ⟨out ++ [0 + a], 2, rest, lost, fun p ls => by rw [rd, H]; simp⟩

/-- The runs right of the turning place are runs of the row that was read. -/
theorem rd_rest (p : Nat) (ls qs : List Nat) (h : Pos1 qs) : ∀ q ∈ (rd p ls qs).2.1, 1 ≤ q := by
  induction p, ls, qs using rd.induct with
  | case1 p ls => simp [rd]
  | case2 p ls qs => simp only [rd]; exact h
  | case3 p ls qs ih => rw [rd]; exact ih (fun q hq => h q (List.mem_of_mem_tail hq))
  | case4 p ls => simp [rd]
  | case5 p ls qs => exact absurd (h 0 (by simp)) (by omega)
  | case6 p ls r qs ih => rw [rd]; exact ih (fun q hq => h q (List.mem_of_mem_tail (by simpa using hq)))
  | case7 p ls qs ih => rw [rd]; exact ih (fun q hq => h q (List.mem_of_mem_tail hq))
  | case8 p ls r qs ih => rw [rd]; exact ih (fun q hq => h q hq)

theorem rd_lost (p : Nat) (ls qs : List Nat) : (rd p ls qs).2.2 ≤ 1 := by
  induction p, ls, qs using rd.induct <;> simp_all [rd]

/-- The head goes right over unknown runs `as`, towards the run `m`: it turns back before it gets there, or it arrives with 1 to any
number of ones pending, or it arrives with at least 4 ones pending after it has taken one cell away from `m`. -/
theorem unknown_leads (n m : Nat) (hn : 23 ≤ n) (hm : 1 ≤ m) (bs : List Nat) (p : Nat) (ls as : List Nat) (h : Pos1 as)
    (hp : 1 ≤ p ∨ ∃ a as', as = (a + 1) :: as') :
    (∃ p' ls' as', (∀ a ∈ as', 1 ≤ a) ∧ Leads (BB p ls (as ++ m :: bs ++ ones n)) (CC (p' :: ls') (as' ++ m :: bs ++ ones n))) ∨
    (∃ p' ls', 1 ≤ p' ∧ Leads (BB p ls (as ++ m :: bs ++ ones n)) (BB p' ls' (m :: bs ++ ones n))) ∨
    (∃ p' ls', 4 ≤ p' ∧ Leads (BB p ls (as ++ m :: bs ++ ones n)) (BB p' ls' ((m - 1) :: bs ++ ones n))) := by
  have lift : ∀ {c c' : Config}, Leads c c' →
      ((∃ p' ls' as', (∀ a ∈ as', 1 ≤ a) ∧ Leads c' (CC (p' :: ls') (as' ++ m :: bs ++ ones n))) ∨
        (∃ p' ls', 1 ≤ p' ∧ Leads c' (BB p' ls' (m :: bs ++ ones n))) ∨
        (∃ p' ls', 4 ≤ p' ∧ Leads c' (BB p' ls' ((m - 1) :: bs ++ ones n)))) →
      ((∃ p' ls' as', (∀ a ∈ as', 1 ≤ a) ∧ Leads c (CC (p' :: ls') (as' ++ m :: bs ++ ones n))) ∨
        (∃ p' ls', 1 ≤ p' ∧ Leads c (BB p' ls' (m :: bs ++ ones n))) ∨
        (∃ p' ls', 4 ≤ p' ∧ Leads c (BB p' ls' ((m - 1) :: bs ++ ones n)))) := by
    rintro c c' h (⟨a, b, d, e, f⟩ | ⟨a, b, e, f⟩ | ⟨a, b, e, f⟩)
    · exact Or.inl ⟨a, b, d, e, h.trans f⟩
    · exact Or.inr (Or.inl ⟨a, b, e, h.trans f⟩)
    · exact Or.inr (Or.inr ⟨a, b, e, h.trans f⟩)
  have go : ∀ {k p p' : Nat} {ls ls' qs qs' : List Nat}, k ≤ 8 → steps k (BB p ls (qs ++ ones n)) = some (BB p' ls' qs') →
      Leads (BB p ls (qs ++ ones n)) (BB p' ls' qs') :=
    fun hk hs => Leads.of hs (BB_far _ _ _ n _ (by omega))
  induction p, ls, as using rd.induct with
  | case1 p ls =>
    rcases hp with hp | ⟨_, _, h⟩
    · exact Or.inr (Or.inl ⟨p, ls, hp, Leads.refl _⟩)
    · cases h
  | case2 p ls qs =>
    exact Or.inl ⟨p, ls, qs, h, Leads.of (read0 p ls (qs ++ m :: bs ++ ones n)) (BB_far p ls (0 :: qs ++ m :: bs) n _ (by omega))⟩
  | case3 p ls qs ih =>
    exact lift (go (qs := 1 :: qs ++ m :: bs) (by omega) (read1 p ls (qs ++ m :: bs ++ ones n)))
      (ih (fun q hq => h q (List.mem_of_mem_tail hq)) (Or.inl (by omega)))
  | case4 p ls =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact Or.inr (Or.inr ⟨p + 4, ls, by omega, go (qs := 2 :: (m + 1) :: bs) (by omega) (read2 p m ls (bs ++ ones n))⟩)
  | case5 p ls qs => exact absurd (h 0 (by simp)) (by omega)
  | case6 p ls r qs ih =>
    exact lift (go (qs := 2 :: (r + 1) :: qs ++ m :: bs) (by omega) (read2 p r ls (qs ++ m :: bs ++ ones n)))
      (ih (fun q hq => h q (List.mem_of_mem_tail (by simpa using hq))) (Or.inl (by omega)))
  | case7 p ls qs ih =>
    exact lift (go (qs := 3 :: qs ++ m :: bs) (by omega) (read3 p ls (qs ++ m :: bs ++ ones n)))
      (ih (fun q hq => h q (List.mem_of_mem_tail hq)) (Or.inl (by omega)))
  | case8 p ls r qs ih =>
    exact lift (go (qs := (r + 4) :: qs ++ m :: bs) (by omega) (read4 p r ls (qs ++ m :: bs ++ ones n)))
      (ih (fun q hq => h q hq) (Or.inr ⟨_, _, rfl⟩))

/-! ### The run limit on rows -/

theorem limit {t : Nat} {ls qs : List Nat} (h : Good t (CC ls qs)) : (∀ r ∈ ls, r ≤ 21) ∧ ∀ q ∈ qs, q ≤ 21 := by
  obtain ⟨h1, h2, h3⟩ := h
  have H := RunLimit.runs_below_22 h1 h2 rfl
  have H : ¬ DfaPair.LongRun 22 (CC ls qs) := by
    rcases H with ⟨m, d, a, b, e, f⟩ | H
    · exact absurd f (h3 m d a b e)
    · exact H
  have rl : ∀ (k : Nat) (s : Tape), rep k [true] s = app (List.replicate k true) s := by
    intro k s; induction k with
    | zero => rfl
    | succ k ih => show cons true (rep k [true] s) = _; rw [ih]; rfl
  have key : ∀ (rs : List Nat) (r : Nat), r ∈ rs → 22 ≤ r → ∃ w t, enc rs = app w (app (List.replicate 22 true) t) := by
    intro rs r
    induction rs with
    | nil => intro h; cases h
    | cons a rs ih =>
      intro hr h22
      by_cases e : r = a
      · subst e
        refine ⟨[], rep (r - 22) [true] (cons false (enc rs)), ?_⟩
        show rep r _ _ = _
        rw [app_nil, ← rl, ← rep_add, show 22 + (r - 22) = r by omega]
      · obtain ⟨w, t, h⟩ := ih (by simpa [e] using hr) h22
        refine ⟨List.replicate a true ++ false :: w, t, ?_⟩
        show rep a _ _ = _
        rw [h, rl, ← app_app]; rfl
  constructor
  · intro r hr
    by_cases h22 : 22 ≤ r
    · obtain ⟨w, t, e⟩ := key ls r hr h22
      exfalso; apply H
      cases w with
      | nil =>
        refine Or.inr (Or.inr ⟨21, 0, t, cons false (enc qs), by omega, ?_, ?_, rfl⟩)
        · show enc ls 0 = true
          rw [e, app_nil, List.replicate_succ, app_cons, cons_zero]
        · show TM.tail (enc ls) = _
          rw [e, app_nil, List.replicate_succ, app_cons, tail_cons]
      | cons b w => exact Or.inl ⟨w, t, by show TM.tail (enc ls) = _; rw [e, app_cons, tail_cons]⟩
    · omega
  · intro q hq
    by_cases h22 : 22 ≤ q
    · obtain ⟨w, t, e⟩ := key qs q hq h22
      exfalso; apply H
      exact Or.inr (Or.inl ⟨false :: w, t, by show cons false (enc qs) = _; rw [e, app_cons]⟩)
    · omega

end H726.Tail

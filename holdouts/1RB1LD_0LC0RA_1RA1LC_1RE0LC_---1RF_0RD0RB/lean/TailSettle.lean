import TailPass

/-! What a claim says about the machine, and why the successors of a claim are right. -/

namespace H726.Tail

open TM

/-- Length of the tail that is needed at loss 0. -/
def N0 : Nat := 90

/-- At some time from `T` on the head is at the turn at an empty run (`0`, with `q` left of it), all runs right of it are nonempty, and
the claim "first `rs`, then a run with length in `M`, at most `l` copies lost" is true of the tape. -/
def Holds (T M : Nat) (rs : List Nat) (l : Nat) : Prop :=
  ∃ t R q L n m rest, T ≤ t ∧ Good t (CC (0 :: q :: L) (R ++ ones n)) ∧ (∀ r ∈ R, 1 ≤ r) ∧
    rs ++ m :: rest = R.reverse ++ 0 :: q :: L ∧ M.testBit m = true ∧ N0 ≤ n + l

theorem Leads.good {c c' : Config} (h : Leads c c') {T t : Nat} (ht : T ≤ t) (hg : Good t c) : ∃ t', T ≤ t' ∧ Good t' c' := by
  obtain ⟨t', h1, h2⟩ := h t hg
  exact ⟨t', by omega, h2⟩

theorem CC_pad (ls qs : List Nat) (z : Nat) : CC (ls ++ List.replicate z 0) qs = CC ls qs := by
  simp only [CC, enc_pad]

/-- The first empty run of a row that ends with two of them. -/
theorem first_zero : ∀ (xs : List Nat), ∃ A q L, xs ++ [0, 0] = A ++ 0 :: q :: L ∧ ∀ a ∈ A, 1 ≤ a
  | [] => ⟨[], 0, [], rfl, by simp⟩
  | 0 :: xs => by
    cases xs with
    | nil => exact ⟨[], 0, [0], rfl, by simp⟩
    | cons x xs => exact ⟨[], x, xs ++ [0, 0], rfl, by simp⟩
  | (x + 1) :: xs => by
    obtain ⟨A, q, L, h1, h2⟩ := first_zero xs
    refine ⟨(x + 1) :: A, q, L, by rw [List.cons_append, h1]; rfl, ?_⟩
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact h2 a ha

theorem pos_app {R : List Nat} {n : Nat} (h : ∀ r ∈ R, 1 ≤ r) : ∀ r ∈ R ++ ones n, 1 ≤ r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h r hr
  · rw [List.eq_of_mem_replicate hr]; omega

/-- From a claim about a head that is somewhere left of nonempty runs to `Holds`: the head goes on to the next empty run. -/
theorem holds_of {T t M l m n : Nat} {ls R rs rest : List Nat} (ht : T ≤ t) (hg : Good t (CC ls (R ++ ones n))) (hR : ∀ r ∈ R, 1 ≤ r)
    (hn : 20 ≤ n) (e : rs ++ m :: rest = R.reverse ++ ls) (hm : M.testBit m = true) (hl : N0 ≤ n + l) : Holds T M rs l := by
  obtain ⟨A, q, L, h1, h2⟩ := first_zero ls
  have hg' := hg
  rw [← CC_pad ls _ 2, show ls ++ List.replicate 2 0 = ls ++ [0, 0] from rfl, h1] at hg'
  have hlim := (limit hg').1
  obtain ⟨t', h3, h4⟩ := (walks A (0 :: q :: L) (R ++ ones n) (fun a ha => ⟨h2 a ha, hlim a (by simp [ha])⟩) (pos_app hR)
    (by simp; omega)).good ht hg'
  rw [← List.append_assoc] at h4
  refine ⟨t', A.reverse ++ R, q, L, n, m, rest ++ [0, 0], h3, h4, ?_, ?_, hm, hl⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h2 r (by simpa using hr)
    · exact hR r hr
  · rw [List.reverse_append, List.reverse_reverse, List.append_assoc, ← h1, ← List.append_assoc, ← e]; simp

theorem testBit_ALL {m : Nat} : ALL.testBit m = decide (m < 22) := by
  rw [show ALL = 2 ^ 22 - 1 from rfl, Nat.testBit_two_pow_sub_one]

/-- The claim that says nothing. -/
theorem holds_root {T t n : Nat} {ls R : List Nat} (ht : T ≤ t) (hg : Good t (CC ls (R ++ ones n))) (hR : ∀ r ∈ R, 1 ≤ r)
    (hn : N0 ≤ n) : Holds T ALL [] 0 := by
  have hg' := hg
  rw [← CC_pad ls _ 1] at hg'
  obtain ⟨m, rest, e⟩ : ∃ m rest, R.reverse ++ (ls ++ List.replicate 1 0) = m :: rest := by
    cases h : R.reverse ++ (ls ++ List.replicate 1 0) with
    | nil => simp at h
    | cons m rest => exact ⟨m, rest, rfl⟩
  have hl := limit hg'
  refine holds_of ht hg' hR (by simp only [N0] at hn; omega) (m := m) (rest := rest) e.symm ?_ (by omega)
  rw [testBit_ALL]
  have : m ∈ R.reverse ++ (ls ++ List.replicate 1 0) := by rw [e]; simp
  have : m ≤ 21 := by
    rcases List.mem_append.1 this with h | h
    · exact hl.2 m (List.mem_append_left _ (by simpa using h))
    · exact hl.1 m h
  simp; omega

/-! ### Settling -/

/-- The situation inside `settle`. -/
def Sit (T M : Nat) (ls qs : List Nat) (l : Nat) : Prop :=
  ∃ t n m rest, T ≤ t ∧ Good t (CC (ls ++ m :: rest) (qs ++ ones n)) ∧ (∀ q ∈ qs, 1 ≤ q) ∧ M.testBit m = true ∧ N0 ≤ n + l ∧ l ≤ maxLoss

theorem Sit.len {n l : Nat} (h : N0 ≤ n + l) (h' : l ≤ maxLoss) : 28 ≤ n := by simp only [N0, maxLoss] at *; omega

/-- What `Pre` promises. -/
def Pre.Ok (T : Nat) : Pre → Prop
  | .drop => Holds T ALL [] 0
  | .fail => True
  | .go M ls qs l => Sit T M ls qs l

theorem foldTail_ok {T t m : Nat} {rest : List Nat} : ∀ (ls : List Nat) (l n : Nat), T ≤ t → 10 ≤ n → Good t (CC (ls ++ m :: rest) (ones n)) →
    N0 ≤ n + l → ∃ t' n', T ≤ t' ∧ 10 ≤ n' ∧ Good t' (CC ((foldTail ls l).1 ++ m :: rest) (ones n')) ∧ N0 ≤ n' + (foldTail ls l).2 := by
  intro ls l n ht hn hg hl
  induction ls, l using foldTail.induct generalizing t n with
  | case1 ls l ih =>
    rw [foldTail]
    obtain ⟨t', h1, h2⟩ := (walk_ones 1 n (ls ++ m :: rest) hn).good ht hg
    exact ih (n + 1) h1 (by omega) h2 (by omega)
  | case2 ls l h =>
    have : foldTail ls l = (ls, l) := by
      unfold foldTail
      split
      · exact absurd rfl (h _ _ rfl)
      · rfl
    rw [this]; exact ⟨t, n, ht, hn, hg, hl⟩

theorem after_ok {T t n m M l : Nat} {rest : List Nat} (x : List Nat × List Nat × Nat) (ht : T ≤ t) (hx : x.2.2 ≤ 1) (hn : 28 ≤ n)
    (hg : Good t (CC (x.1 ++ m :: rest) (x.2.1 ++ ones (n - x.2.2)))) (hq : ∀ q ∈ x.2.1, 1 ≤ q) (hm : M.testBit m = true)
    (hl : N0 ≤ n + l) : (after M x l).Ok T := by
  obtain ⟨ls, qs, lost⟩ := x
  simp only at hx hg hq
  have h0 : N0 ≤ n - lost + (l + lost) := by omega
  cases qs with
  | nil =>
    simp only [after]
    obtain ⟨t', n', h1, h2, h3, h4⟩ := foldTail_ok ls (l + lost) (n - lost) ht (by omega) hg h0
    split
    · rename_i h; exact holds_root (R := []) h1 h3 (by simp) (by omega)
    · split
      · trivial
      · exact ⟨t', n', m, rest, h1, h3, by simp, hm, h4, by omega⟩
  | cons q qs =>
    simp only [after]
    split
    · rename_i h; exact holds_root ht hg hq (by omega)
    · split
      · trivial
      · exact ⟨t, _, m, rest, ht, hg, hq, hm, h0, by omega⟩

theorem bit_testBit {r m : Nat} (h : (bit r).testBit m = true) : m = r := by
  by_cases hr : r < 22
  · have : bit r = 2 ^ r := by
      have : ∀ r < 22, bit r = 2 ^ r := by decide
      exact this r hr
    rw [this, Nat.testBit_two_pow] at h
    have h : r = m := by simpa using h
    exact h.symm
  · have : bit r = 0 := by
      show pows.getD r 0 = 0
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by show pows.size ≤ r; rw [show pows.size = 22 by decide]; omega)]; rfl
    rw [this, Nat.zero_testBit] at h; cases h

theorem srd_rd (a : Nat) (qs : List Nat) (p : Nat) (ls : List Nat) :
    rd (p + a) ls qs = ((srd a qs).1 ++ (p + (srd a qs).2.1) :: ls, (srd a qs).2.2.1, (srd a qs).2.2.2) := by
  induction a, qs using srd.induct with
  | case1 a => simp [rd, srd]
  | case2 a qs => simp [rd, srd]
  | case3 a qs out rest lost e =>
    obtain ⟨o, b, r, k, H⟩ := rd_shape qs _ (Nat.le_refl _)
    have h1 := H 1 []
    rw [e] at h1; cases h1
    rw [rd, srd, e, H]; simp
  | case4 a => simp [rd, srd, Nat.add_assoc]
  | case5 a qs => simp [rd, srd, Nat.add_assoc]
  | case6 a r qs ih => rw [rd, srd, ← ih, Nat.add_assoc]
  | case7 a qs ih => rw [rd, srd, ← ih, Nat.add_assoc]
  | case8 a r qs out rest lost e =>
    obtain ⟨o, b, r', k, H⟩ := rd_shape ((r + 1) :: qs) _ (Nat.le_refl _)
    have h1 := H 0 []
    rw [e] at h1; cases h1
    rw [rd, srd, e, H]; simp [Nat.add_assoc]

theorem enter_ok {T t n p P l : Nat} {ls qs : List Nat} (ht : T ≤ t) (hn : 28 ≤ n) (hg : Good t (BB p ls (qs ++ ones n))) (hq : Pos1 qs)
    (hp : p ≤ 21 → P.testBit p = true) (hl : N0 ≤ n + l) : (enter P qs l).Ok T := by
  obtain ⟨t', h1, h2⟩ := (rd_leads n (by omega) p ls qs hq).good ht hg
  have h3 := srd_rd 0 qs p ls
  rw [Nat.add_zero] at h3
  have h4 := rd_lost p ls qs
  have h5 := rd_rest p ls qs hq
  rw [h3] at h2 h4 h5
  have h6 := (limit h2).1 (p + (srd 0 qs).2.1) (by simp)
  generalize hs : srd 0 qs = s at h2 h4 h5 h6
  obtain ⟨out, a, rest, lost⟩ := s
  simp only [enter, hs]
  simp only at h2 h4 h5 h6
  have hb : ((P * bit a) &&& ALL).testBit (p + a) = true := by
    have : ∀ r < 22, bit r = 2 ^ r := by decide
    rw [Nat.testBit_and, testBit_ALL, this a (by omega), ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hp (by omega)]; omega
  split
  · rename_i h; rw [h, Nat.zero_testBit] at hb; cases hb
  · exact after_ok (out, rest, lost) h1 h4 hn h2 h5 hb hl

/-- What `Out` promises: `none` for a failure. -/
def Out.Ok (T : Nat) : Out → Prop
  | .drop => Holds T ALL [] 0
  | .fail => True
  | .keep x => Holds T x.M (runs x.a x.b x.c x.d).reverse x.l

theorem digits_acc (w : Nat) (acc : List Nat) : digits w acc = digits w [] ++ acc := by
  induction w using Nat.strongRecOn generalizing acc with
  | _ w ih =>
    by_cases h : w = 0
    · subst h; simp [digits]
    · rw [digits, dite_eq_right h, ih (w / 32) (by omega), digits.eq_def w [], dite_eq_right h, ih (w / 32) (by omega) [w % 32]]; simp

theorem digits_zero (acc : List Nat) : digits 0 acc = acc := by simp [digits]

theorem digits_push {w r : Nat} (h1 : 1 ≤ r) (h2 : r < 32) (acc : List Nat) : digits (w * 32 + r) acc = digits w (r :: acc) := by
  rw [digits, dite_eq_right (by omega), show (w * 32 + r) / 32 = w by omega, show (w * 32 + r) % 32 = r by omega]

theorem runs_acc (a b c d : Nat) (acc : List Nat) : digits d (digits c (digits b (digits a acc))) = runs a b c d ++ acc := by
  simp only [runs]
  rw [digits_acc a acc, digits_acc b, digits_acc c, digits_acc d, digits_acc b (digits a []), digits_acc c (digits b [] ++ _),
    digits_acc d (digits c [] ++ _)]
  simp

/-- `push` does nothing or adds the run. -/
theorem push_cases {α : Type} (a b c d r : Nat) (x : Unit → α) (y : Nat → Nat → Nat → Nat → α) :
    push a b c d r x y = x () ∨ ∃ a' b' c' d', push a b c d r x y = y a' b' c' d' ∧ runs a' b' c' d' = runs a b c d ++ [r] := by
  unfold push
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr ⟨_, _, _, _, rfl, by rw [← runs_acc]; simp only [runs]; rw [digits_push (by omega) (by omega)]⟩
    · split
      · rename_i hd
        subst hd
        refine Or.inr ⟨_, _, _, _, rfl, ?_⟩
        rw [← runs_acc]; simp only [runs, digits_zero]
        rw [show r = 0 * 32 + r by omega, digits_push (by omega) (by omega), digits_zero]; simp
      · exact Or.inl rfl

theorem pack_ok (M l : Nat) : ∀ (qs : List Nat) (a b c d : Nat), pack M l qs a b c d = .fail ∨
    ∃ a' b' c' d', pack M l qs a b c d = .keep ⟨M, l, a', b', c', d'⟩ ∧ runs a' b' c' d' = runs a b c d ++ qs
  | [], a, b, c, d => Or.inr ⟨a, b, c, d, rfl, by simp⟩
  | q :: qs, a, b, c, d => by
    rw [pack]
    rcases push_cases a b c d q (fun _ => Out.fail) (fun a b c d => pack M l qs a b c d) with h | ⟨a', b', c', d', h1, h2⟩
    · exact Or.inl h
    · rw [h1]
      rcases pack_ok M l qs a' b' c' d' with h | ⟨a2, b2, c2, d2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨a2, b2, c2, d2, h3, by rw [h4, h2]; simp⟩

theorem settle_ok {T : Nat} : ∀ (f M : Nat) (ls qs : List Nat) (l : Nat), Sit T M ls qs l → (settle f M ls qs l).Ok T
  | 0, _, _, _, _, _ => trivial
  | f + 1, M, ls, qs, l, h => by
    have next : ∀ x : Pre, x.Ok T → Out.Ok T (match x with | .drop => .drop | .fail => .fail | .go M ls qs l => settle f M ls qs l) := by
      intro x hx
      cases x with
      | drop => exact hx
      | fail => trivial
      | go M ls qs l => exact settle_ok f M ls qs l hx
    obtain ⟨t, n, m, rest, h1, h2, h3, h4, h5, h6⟩ := h
    have hn := Sit.len h5 h6
    match ls with
    | [] =>
      rw [settle]
      have key : ∀ (M' m' : Nat) (rest' qs' : List Nat), qs'.reverse ++ m' :: rest' = qs.reverse ++ (([] : List Nat) ++ m :: rest) →
          M'.testBit m' = true → (pack M' l qs' 0 0 0 0).Ok T := by
        intro M' m' rest' qs' e hm
        rcases pack_ok M' l qs' 0 0 0 0 with h | ⟨a, b, c, d, h7, h8⟩
        · rw [h]; trivial
        · rw [h7]
          show Holds T M' (runs a b c d).reverse l
          rw [h8, show runs 0 0 0 0 = [] by simp [runs, digits_zero], List.nil_append]
          exact holds_of h1 h2 h3 (by omega) (m := m') (rest := rest') e hm h5
      unfold packTop
      dsimp only
      split
      · exact key M m rest qs rfl h4
      · split
        · trivial
        · rename_i q qs' e
          have e2 : qs = qs.take (qs.length - 49) ++ q :: qs' := by rw [← e, List.take_append_drop]
          have hq : q ≤ 21 := (limit h2).2 q (List.mem_append_left _ (by rw [e2]; simp))
          refine key (bit q) q ((qs.take (qs.length - 49)).reverse ++ m :: rest) qs' ?_ ?_
          · conv => rhs; rw [e2]
            simp
          · rw [show bit q = 2 ^ q from (by decide : ∀ r < 22, bit r = 2 ^ r) q (by omega), Nat.testBit_two_pow]; simp
    | [0] =>
      rw [settle]
      apply next
      obtain ⟨t', h7, h8⟩ := (Leads.of (fill m rest (qs ++ ones n)) (CC_far _ _ (pos_app h3) _ (by simp; omega))).good h1 h2
      refine enter_ok h7 hn h8 (fun q hq => h3 q (List.mem_of_mem_tail hq)) ?_ h5
      intro _
      rw [show M * 4 = M <<< 2 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
      simp [h4]
    | 0 :: q :: ls =>
      rw [settle]
      apply next
      obtain ⟨t', h7, h8⟩ := (Leads.of (fill q (ls ++ m :: rest) (qs ++ ones n)) (CC_far _ _ (pos_app h3) _ (by simp; omega))).good h1 h2
      have hq : Pos1 qs := fun q hq => h3 q (List.mem_of_mem_tail hq)
      obtain ⟨t2, h9, h10⟩ := (rd_leads n (by omega) (q + 2) (ls ++ m :: rest) qs hq).good h7 h8
      have e : rd (q + 2) (ls ++ m :: rest) qs = ((rd (q + 2) ls qs).1 ++ m :: rest, (rd (q + 2) ls qs).2) := by
        obtain ⟨o, a, r, k, H⟩ := rd_shape qs _ (Nat.le_refl _)
        rw [H, H]; simp
      rw [e] at h10
      exact after_ok _ h9 (rd_lost _ _ _) hn h10 (rd_rest _ _ _ hq) h4 h5
    | (r + 1) :: ls =>
      rw [settle]
      split
      · rename_i h
        have := (limit h2).1 (r + 1) (by simp)
        omega
      · apply settle_ok f
        have := (limit h2).1 (r + 1) (by simp)
        obtain ⟨t', h7, h8⟩ := (Leads.of (walk r (ls ++ m :: rest) (qs ++ ones n)) (CC_far _ _ (pos_app h3) _ (by simp; omega))).good h1 h2
        exact ⟨t', n, m, rest, h7, h8, by
          intro q hq; rcases List.mem_cons.1 hq with rfl | hq
          · omega
          · exact h3 q hq, h4, h5, h6⟩

theorem ofPre_ok {T : Nat} {x : Pre} (h : x.Ok T) : (ofPre x).Ok T := by
  cases x with
  | drop => exact h
  | fail => trivial
  | go M ls qs l => exact settle_ok _ M ls qs l h

/-! ### One pass from a claim -/

theorem succM_mem {M l : Nat} {qs : List Nat} : ∀ (k m : Nat), m ≤ k → M.testBit m = true →
    (m = 0 → ofPre (enter (ALL * 4) qs l) ∈ succM M qs l k) ∧
    (∀ r, m = r + 1 → ofPre (enter P0 ((r + 1) :: qs) l) ∈ succM M qs l k ∧ ofPre (enter P1 (r :: qs) l) ∈ succM M qs l k)
  | 0, m, h, hb => by
    obtain rfl : m = 0 := by omega
    exact ⟨fun _ => by simp [succM, hb], fun r h => by omega⟩
  | k + 1, m, h, hb => by
    by_cases e : m = k + 1
    · subst e
      refine ⟨fun h => by omega, fun r h => ?_⟩
      obtain rfl : k = r := by omega
      simp [succM, hb]
    · obtain ⟨h1, h2⟩ := succM_mem (l := l) (qs := qs) k m (by omega) hb
      have key : ∀ x, x ∈ succM M qs l k → x ∈ succM M qs l (k + 1) := by
        intro x hx
        rw [succM]; split
        · simp [hx]
        · exact hx
      exact ⟨fun h => key _ (h1 h), fun r h => ⟨key _ (h2 r h).1, key _ (h2 r h).2⟩⟩

theorem row_split {A B : List Nat} {m q : Nat} {rest L : List Nat} (h : A ++ m :: rest = B ++ 0 :: q :: L) (hA : ∀ a ∈ A, 1 ≤ a) :
    (m = 0 ∧ A = B) ∨ ∃ C, B = A ++ m :: C := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp at h; exact Or.inl ⟨h.1, rfl⟩
    | cons b B => simp at h; exact Or.inr ⟨B, by simp [h.1]⟩
  | cons a A ih =>
    cases B with
    | nil => simp at h; have := hA a (by simp); omega
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h (fun x hx => hA x (by simp [hx])) with ⟨h1, h2⟩ | ⟨C, h2⟩
      · exact Or.inl ⟨h1, by rw [h2]⟩
      · exact Or.inr ⟨C, by rw [h2]; rfl⟩

/-- One pass later the claim holds again, or one of its successors does (or one of them is a failure). -/
theorem step_ok {T M l : Nat} {rs : List Nat} (hl : l ≤ maxLoss) (hr : ∀ r ∈ rs, 1 ≤ r) (h : Holds T M rs l) :
    Holds (T + 1) M rs l ∨ ∃ o ∈ succM M rs.reverse l 21, o.Ok (T + 1) := by
  obtain ⟨t, R, q, L, n, m, rest, h1, h2, h3, h4, h5, h6⟩ := h
  have hn := Sit.len h6 hl
  have hlim := limit h2
  have hm21 : m ≤ 21 := by
    have : m ∈ R.reverse ++ 0 :: q :: L := by rw [← h4]; simp
    rcases List.mem_append.1 this with h | h
    · exact hlim.2 m (List.mem_append_left _ (by simpa using h))
    · exact hlim.1 m h
  have hq21 : q ≤ 21 := hlim.1 q (by simp)
  have g1 : Good (t + 2) (BB (q + 2) L (R ++ ones n)) := h2.run (fill q L (R ++ ones n)) (CC_far _ _ (pos_app h3) _ (by simp; omega))
  have ht : T + 1 ≤ t + 2 := by omega
  obtain ⟨s1, s2⟩ := succM_mem (M := M) (l := l) (qs := rs.reverse) 21 m hm21 h5
  rcases row_split h4 hr with ⟨rfl, e⟩ | ⟨C, e⟩
  · obtain rfl : R = rs.reverse := by rw [e, List.reverse_reverse]
    refine Or.inr ⟨_, s1 rfl, ofPre_ok (enter_ok ht hn g1 (fun x hx => h3 x (List.mem_of_mem_tail hx)) ?_ h6)⟩
    intro _
    rw [show ALL * 4 = ALL <<< 2 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft, testBit_ALL]
    simp; omega
  · obtain rfl : R = C.reverse ++ m :: rs.reverse := by
      have := congrArg List.reverse e
      simpa using this
    have hm1 : 1 ≤ m := h3 m (by simp)
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hrs : ∀ x ∈ rs.reverse, 1 ≤ x := fun x hx => hr x (by simpa using hx)
    rcases unknown_leads n (r + 1) (by omega) (by omega) rs.reverse (q + 2) L C.reverse
        (fun x hx => h3 x (List.mem_append_left _ (List.mem_of_mem_tail hx))) (Or.inl (by omega)) with
      ⟨p', ls', as', h7, h8⟩ | ⟨p', ls', h7, h8⟩ | ⟨p', ls', h7, h8⟩
    · obtain ⟨t', h9, h10⟩ := h8.good ht g1
      refine Or.inl (holds_of h9 h10 ?_ (by omega) (m := r + 1) (rest := as'.reverse ++ p' :: ls') (by simp) h5 h6)
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h7 x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hrs x hx
    · obtain ⟨t', h9, h10⟩ := h8.good ht g1
      refine Or.inr ⟨_, (s2 r rfl).1, ofPre_ok (enter_ok h9 hn h10 hrs ?_ h6)⟩
      intro hp
      have : ∀ p ≤ 21, 1 ≤ p → P0.testBit p = true := by decide
      exact this p' hp h7
    · obtain ⟨t', h9, h10⟩ := h8.good ht g1
      refine Or.inr ⟨_, (s2 r rfl).2, ofPre_ok (enter_ok h9 hn h10 hrs ?_ h6)⟩
      intro hp
      have : ∀ p ≤ 21, 4 ≤ p → P1.testBit p = true := by decide
      exact this p' hp h7

end H726.Tail

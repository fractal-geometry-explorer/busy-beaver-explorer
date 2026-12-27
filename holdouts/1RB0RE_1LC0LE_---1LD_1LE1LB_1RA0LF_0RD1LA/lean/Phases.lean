import Fast

/-!
# The phases on lists of numbers

The parts of the large phases, on the lists of `Lists.lean`, with **any** list behind them on both sides:

* `sweep`: from the turn on the left over any list of blocks to the first two empty blocks, and the turn there;
* `cut_ones`: coming back over words 6 6 … 6, the head cuts a block of any size behind them into fives;
* `rounds`: every pass over the words turns two fives into one more word, and the block at the turn grows by 5;
* `drain`, `build`, `build2`, `rebuild_list`: the rules of `Chain.lean` and `Rebuild.lean`, read as rules on lists.
-/

namespace H39050.Phases

open TM Lists Fast

/-- `n` words. -/
abbrev w (n : Nat) : List Nat := List.replicate n 6

theorem rep_snoc (n a : Nat) (l : List Nat) : List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  rw [show a :: l = [a] ++ l from rfl, ← List.append_assoc, ← List.replicate_succ']

theorem bump_bump (a b : Nat) (r : List Nat) : bump a (bump b r) = bump (a + b) r := by
  simp only [bump, hd, List.tail_cons, Nat.add_assoc]

/-- The steps of a crossing to the right. -/
def len (ks : List Nat) : Nat := (ks.map fun k => 5 * k - 3).sum

theorem carry_go : ∀ (ks l r : List Nat), (∀ k ∈ ks, 0 < k) →
    Go (.A, 1 :: l, ks ++ r) (len ks) (.A, 1 :: (ks.reverse ++ l), r)
  | [], _, _, _ => Go.refl _
  | 0 :: _, _, _, h => absurd (h 0 (by simp)) (by simp)
  | (a + 1) :: ks, l, r, h => by
    have h1 : Go (.A, 1 :: l, (a + 1) :: (ks ++ r)) (5 * a + 2) (.A, 1 :: (a + 1) :: l, ks ++ r) := one_go rfl rfl
    refine (h1.trans (carry_go ks ((a + 1) :: l) r fun k hk => h k (by simp [hk]))).of_eq rfl ?_ (by simp)
    simp only [len, List.map_cons, List.sum_cons]; omega

/-- To the first two empty blocks and the turn there: any list `ks` of nonempty blocks, any `l` and `r` behind. -/
theorem sweep (ks l r : List Nat) (h : ∀ k ∈ ks, 0 < k) :
    Go (.A, 1 :: l, ks ++ 0 :: 0 :: r) (len ks + 5) (.C, ks.reverse ++ l, bump 4 r) := by
  have h1 : Go (.A, 1 :: (ks.reverse ++ l), 0 :: 0 :: r) 5 (.C, ks.reverse ++ l, bump 3 (bump 1 r)) :=
    .trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl)
  exact ((carry_go ks l _ h).trans h1).of_eq rfl rfl (by rw [bump_bump])

/-- One word, or one more block after it. -/
theorem back1 (z : Nat) (s r : List Nat) :
    Go (.C, 6 :: (z + 2) :: s, r) 36 (.C, (z + 1) :: s, 4 :: 0 :: 0 :: bump 1 r) := by
  have a : next (.C, 6 :: (z + 2) :: s, r) = some (.E, (z + 3) :: s, 0 :: 0 :: 0 :: 0 :: 0 :: bump 1 r) := by
    simp [next, bump, hd]; omega
  have b : next (.A, (z + 1) :: s, 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: bump 1 r) =
      some (.A, 1 :: (z + 1) :: s, 0 :: 0 :: 0 :: 0 :: 0 :: bump 1 r) := by simp [next, bump, hd]
  exact .trans (m := 22) (one_go a rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go b rfl)
    (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))

theorem back2 (y : Nat) (l R : List Nat) : Go (.C, 5 :: (y + 2) :: l, 4 :: R) 21 (.C, (y + 1) :: l, 4 :: 6 :: R) := by
  have a : next (.C, 5 :: (y + 2) :: l, 4 :: R) = some (.E, (y + 3) :: l, 0 :: 0 :: 0 :: 6 :: R) := by
    simp [next, bump, hd]; omega
  have b : next (.A, (y + 1) :: l, 1 :: 0 :: 0 :: 0 :: 6 :: R) = some (.A, 1 :: (y + 1) :: l, 0 :: 0 :: 0 :: 6 :: R) := by
    simp [next, bump, hd]
  exact .trans (m := 7) (one_go a rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go b rfl)
    (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))

/-- Back over the words: they stay, one word becomes a 4 and two empty blocks, and the block behind them loses a 1. -/
theorem back (k y : Nat) (l r : List Nat) :
    Go (.C, w (k + 1) ++ (y + 2) :: l, r) (21 * k + 36) (.C, (y + 1) :: l, 4 :: (w k ++ 0 :: 0 :: bump 1 r)) := by
  cases k with
  | zero => exact back1 y l r
  | succ k =>
    have h1 : Go (.C, 6 :: 6 :: (w k ++ (y + 2) :: l), r) 36 (.C, 5 :: (w k ++ (y + 2) :: l), 4 :: 0 :: 0 :: bump 1 r) := back1 4 _ r
    refine (h1.trans ((cross5_go k _ _).trans (back2 y l _))).of_eq rfl (by omega) rfl

/-- The opening: coming back over words, the head cuts a block of any size behind them into fives; `l` and `r` are any lists. -/
theorem cut_ones (k q m : Nat) (l r : List Nat) :
    Go (.C, w (k + 1) ++ (6 * (q + 1) + m + 2) :: l, r) (21 * k + 32 * q + 68)
      (.C, (m + 1) :: l, 4 :: (List.replicate (q + 1) 5 ++ (w k ++ 0 :: 0 :: bump 1 r))) := by
  have h1 := back k (6 * (q + 1) + m) l r
  rw [show 6 * (q + 1) + m + 1 = m + 1 + 6 * (q + 1) by omega] at h1
  refine (h1.trans (crossC_go m l q _)).of_eq rfl (by omega) ?_
  rw [show bump 1 (4 :: (w k ++ 0 :: 0 :: bump 1 r)) = 5 :: (w k ++ 0 :: 0 :: bump 1 r) from rfl, rep_snoc]

/-- One pass: two fives behind the words become one more word, and the block at the turn grows by 5. -/
theorem round (k : Nat) (l r : List Nat) :
    Go (.C, w (k + 1) ++ 5 :: 5 :: l, r) (48 * k + 77) (.C, w (k + 2) ++ l, bump 5 r) := by
  have h1 := back k 3 (5 :: l) r
  have h2 : Go (.C, 4 :: 5 :: l, 4 :: (w k ++ 0 :: 0 :: bump 1 r)) 9 (.A, 1 :: 6 :: l, 6 :: (w k ++ 0 :: 0 :: bump 1 r)) :=
    .trans (m := 7) (one_go rfl rfl) (one_go (n := 2) rfl rfl)
  have h3 := sweep (w (k + 1)) (6 :: l) (bump 1 r) (by simp [w])
  refine (h1.trans (h2.trans h3)).of_eq rfl ?_ ?_
  · simp only [len, w, List.map_replicate, List.sum_replicate_nat]; omega
  · rw [bump_bump, w, List.reverse_replicate, rep_snoc]

/-- All passes: `2 j` fives become `j` words, for any lists `l` and `r`. -/
theorem rounds : ∀ (j k : Nat) (l r : List Nat), ∃ n,
    Go (.C, w (k + 1) ++ (List.replicate (2 * j) 5 ++ l), bump 0 r) n (.C, w (k + 1 + j) ++ l, bump (5 * j) r)
  | 0, _, _, _ => ⟨0, Go.refl _⟩
  | j + 1, k, l, r => by
    have h := round k (List.replicate (2 * j) 5 ++ l) (bump 0 r)
    have ⟨n, h2⟩ := rounds j (k + 1) l (bump 5 r)
    simp only [bump_bump] at h h2
    rw [show 5 * j + 5 = 5 * (j + 1) by omega, show k + 1 + 1 + j = k + 1 + (j + 1) by omega] at h2
    exact ⟨_, h.trans h2⟩

/-! ## From one visit of the left end to the next

A block list is made of words with separators `4 … 4` between them.  Every pass over it takes one word off its far end,
and three passes make one visit. -/

/-- Some number of steps. -/
def Gos (c c' : Conf) : Prop := ∃ n, Go c n c'

theorem Gos.trans {c d e : Conf} (h : Gos c d) (k : Gos d e) : Gos c e :=
  let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, Go.trans h k⟩
theorem Gos.of_eq {c d e : Conf} (h : Gos c d) (hd : d = e) : Gos c e := hd ▸ h

abbrev fours (n : Nat) : List Nat := List.replicate n 4

/-- Coming back over a separator of `j + 1` fours and the word behind it. -/
theorem over (j : Nat) (l R : List Nat) :
    Gos (.C, 5 :: (fours (j + 1) ++ 6 :: l), 4 :: R) (.C, 5 :: l, 4 :: (fours (j + 1) ++ 6 :: R)) := by
  have h3 : ∀ s : List Nat, Go (.C, 3 :: 6 :: l, 4 :: s) 35 (.C, 5 :: l, 4 :: 4 :: s) := fun s =>
    .trans (m := 6) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
      (.trans (m := 2) (one_go rfl rfl) (.trans (m := 4) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl)
      (.trans (m := 2) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))))))
  have h2 := cross3_go j (6 :: l) (4 :: 6 :: R) (by simp)
  have e : fours j ++ 4 :: 6 :: R = 4 :: (fours j ++ 6 :: R) := rep_snoc j 4 (6 :: R)
  rw [e] at h2
  exact ⟨_, (back2 2 _ R).trans (h2.trans (h3 _))⟩

/-- Words with separators, from the far end: `(j, m)` is a separator of j + 1 fours and then m + 1 words. -/
def bk : List (Nat × Nat) → List Nat
  | [] => []
  | (j, m) :: s => fours (j + 1) ++ (w (m + 1) ++ bk s)

/-- The same list from the near end, in front of `R`. -/
def fw : List (Nat × Nat) → List Nat → List Nat
  | [], R => R
  | (j, m) :: s, R => fw s (w (m + 1) ++ (fours (j + 1) ++ R))

theorem fw_rev : ∀ (s : List (Nat × Nat)) (R : List Nat), fw s R = (bk s).reverse ++ R
  | [], _ => rfl
  | (j, m) :: s, R => by simp only [fw, bk, fw_rev s, List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem walk (y : Nat) (l : List Nat) : ∀ (s : List (Nat × Nat)) (R : List Nat),
    Gos (.C, 5 :: (bk s ++ (y + 2) :: l), 4 :: R) (.C, (y + 1) :: l, 4 :: fw s (6 :: R))
  | [], R => ⟨_, back2 y l R⟩
  | (j, m) :: s, R => by
    have h1 := over j (w m ++ (bk s ++ (y + 2) :: l)) R
    have h2 := cross5_go m (bk s ++ (y + 2) :: l) (fours (j + 1) ++ 6 :: R)
    have h3 := walk y l s (w m ++ (fours (j + 1) ++ 6 :: R))
    have e : (.C, 5 :: (bk ((j, m) :: s) ++ (y + 2) :: l), 4 :: R) =
        ((.C, 5 :: (fours (j + 1) ++ 6 :: (w m ++ (bk s ++ (y + 2) :: l))), 4 :: R) : Conf) := by
      simp only [bk, List.append_assoc]; rfl
    rw [e]
    exact (h1.trans ⟨_, h2⟩).trans h3

/-- `c + 1` words, then the separators and words of `s` in front of them: the whole block list. -/
def lev (s : List (Nat × Nat)) (c : Nat) (r : List Nat) : List Nat := fw s (w c ++ 0 :: 0 :: r)

theorem bk_pos : ∀ (s : List (Nat × Nat)), ∀ k ∈ bk s, 0 < k
  | [], k, h => by simp [bk] at h
  | (j, m) :: s, k, h => by
    simp only [bk, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h
    · decide
    · decide
    · exact bk_pos s k h

/-- One pass: out over the whole list, the turn, and back.  The far end loses a word, the block after it gets five 1s. -/
theorem pass (s : List (Nat × Nat)) (c y : Nat) (l r : List Nat) :
    Gos (.A, 1 :: (y + 2) :: l, lev s (c + 1) r) (.C, (y + 1) :: l, 4 :: lev s c (bump 5 r)) := by
  have h1 := sweep ((bk s).reverse ++ w (c + 1)) ((y + 2) :: l) r (by
    intro k h
    rcases List.mem_append.1 h with h | h
    · exact bk_pos s k (List.mem_reverse.1 h)
    · simp [w] at h; omega)
  have e1 : lev s (c + 1) r = ((bk s).reverse ++ w (c + 1)) ++ 0 :: 0 :: r := by simp [lev, fw_rev]
  have e2 : ((bk s).reverse ++ w (c + 1)).reverse ++ (y + 2) :: l = 6 :: (w c ++ (bk s ++ (y + 2) :: l)) := by
    simp only [w, List.reverse_append, List.reverse_reverse, List.reverse_replicate, List.append_assoc]; rfl
  rw [← e1, e2] at h1
  refine .trans ⟨_, h1⟩ ?_
  have b1 : bump 1 (bump 4 r) = bump 5 r := bump_bump ..
  cases c with
  | zero =>
    cases s with
    | nil => have h2 := back1 y l (bump 4 r); rw [b1] at h2; exact ⟨_, h2⟩
    | cons a s =>
      obtain ⟨j, m⟩ := a
      -- the 6 is taken by the first four, and the rest is as in `over` and `walk`
      have h2 := back1 2 (fours j ++ 6 :: (w m ++ (bk s ++ (y + 2) :: l))) (bump 4 r)
      rw [b1] at h2
      have h3 := cross3_go j (6 :: (w m ++ (bk s ++ (y + 2) :: l))) (4 :: 0 :: 0 :: bump 5 r) (by simp)
      have e : fours j ++ 4 :: 0 :: 0 :: bump 5 r = 4 :: (fours j ++ 0 :: 0 :: bump 5 r) := rep_snoc j 4 _
      rw [e] at h3
      have h4 : ∀ l s : List Nat, Go (.C, 3 :: 6 :: l, 4 :: s) 35 (.C, 5 :: l, 4 :: 4 :: s) := fun l s =>
        .trans (m := 6) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
          (.trans (m := 2) (one_go rfl rfl) (.trans (m := 4) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl)
          (.trans (m := 2) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))))))
      have h5 := cross5_go m (bk s ++ (y + 2) :: l) (4 :: (fours j ++ 0 :: 0 :: bump 5 r))
      have h6 := walk y l s (w m ++ 4 :: (fours j ++ 0 :: 0 :: bump 5 r))
      refine Gos.trans ⟨36, ?_⟩ (Gos.trans ⟨_, h3⟩ (Gos.trans ⟨_, h4 _ _⟩ (Gos.trans ⟨_, h5⟩ h6)))
      simpa only [bk, w, fours, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc] using h2
  | succ c =>
    have h2 : Go (.C, 6 :: 6 :: (w c ++ (bk s ++ (y + 2) :: l)), bump 4 r) 36
        (.C, 5 :: (w c ++ (bk s ++ (y + 2) :: l)), 4 :: 0 :: 0 :: bump 5 r) := by
      have := back1 4 (w c ++ (bk s ++ (y + 2) :: l)) (bump 4 r); rwa [b1] at this
    have h3 := cross5_go c (bk s ++ (y + 2) :: l) (0 :: 0 :: bump 5 r)
    exact (Gos.trans ⟨_, h2⟩ ⟨_, h3⟩).trans (walk y l s _)

/-- A visit to the left end: the fixed prefix, then the list X. -/
def home (X : List Nat) : Conf := (.E, [1], 0 :: 0 :: 0 :: 6 :: 4 :: 5 :: X)

/-- `k` rules and their steps. -/
def rules : Nat → Conf → Nat → Option (Conf × Nat)
  | 0, c, n => some (c, n)
  | k + 1, c, n => (next c).bind fun d => rules k d (n + cost c)

theorem rules_go : ∀ (k : Nat) {c0 c c' : Conf} {n n' : Nat}, Go c0 n c → rules k c n = some (c', n') → Go c0 n' c'
  | 0, _, _, _, _, _, h, e => by cases e; exact h
  | k + 1, _, c, _, _, _, h, e => by
    unfold rules at e
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
    exact rules_go k (h.trans (next_go hd)) e

theorem leave (X : List Nat) : Go (home X) 110 (.A, [1, 5, 4, 12], X) := rules_go 9 (Go.refl _) rfl
theorem arrive (X : List Nat) : Go (.C, [12], 4 :: X) 122 (home X) := rules_go 16 (Go.refl _) rfl

theorem regain (x : Nat) (l X : List Nat) : Gos (.C, 4 :: x :: l, 4 :: X) (.A, 1 :: (x + 1) :: l, 6 :: X) := by
  refine ⟨9, (Go.trans (m := 7) (one_go rfl rfl) (one_go (n := 2) rfl rfl)).of_eq rfl rfl ?_⟩
  simp [bump, hd, Nat.add_comm]

/-- One more word at the near end of the list. -/
def more : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | [(j, m)] => [(j, m + 1)]
  | a :: b :: s => a :: more (b :: s)

theorem fw_more : ∀ (s : List (Nat × Nat)) (R : List Nat), s ≠ [] → 6 :: fw s R = fw (more s) R
  | [], _, h => absurd rfl h
  | [(_, _)], _, _ => rfl
  | (_, _) :: b :: s, _, _ => fw_more (b :: s) _ (by simp)

theorem more_ne : ∀ (s : List (Nat × Nat)), s ≠ [] → more s ≠ []
  | [], h => absurd rfl h
  | [(_, _)], _ => by simp [more]
  | _ :: _ :: _, _ => by simp [more]

/-- **Build, for every list.** Words with any separators in front of a far block of words: one visit takes three words off the
far end, puts two on the near end, and the block behind grows by 15.  `r` is any list. -/
theorem visit {s : List (Nat × Nat)} (hs : s ≠ []) (c : Nat) (r : List Nat) :
    Gos (home (lev s (c + 3) r)) (home (lev (more (more s)) c (bump 15 r))) := by
  have h1 := pass s (c + 2) 3 [4, 12] r
  have h2 := regain 4 [12] (lev s (c + 2) (bump 5 r))
  have h3 := pass (more s) (c + 1) 3 [12] (bump 5 r)
  have h4 := regain 12 [] (lev (more s) (c + 1) (bump 5 (bump 5 r)))
  have h5 := pass (more (more s)) c 11 [] (bump 5 (bump 5 r))
  have e1 : 6 :: lev s (c + 2) (bump 5 r) = lev (more s) (c + 2) (bump 5 r) := fw_more s _ hs
  have e2 : 6 :: lev (more s) (c + 1) (bump 5 (bump 5 r)) = lev (more (more s)) (c + 1) (bump 5 (bump 5 r)) :=
    fw_more _ _ (more_ne s hs)
  rw [e1] at h2; rw [e2] at h4
  have b : bump 5 (bump 5 (bump 5 r)) = bump 15 r := by simp only [bump_bump]
  rw [b] at h5
  exact .trans ⟨_, leave _⟩ (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans ⟨_, arrive _⟩)))))

/-- **Drain.** One block of words: a visit takes one word off, and the block behind grows by 15. -/
theorem visit_one (c : Nat) (r : List Nat) :
    Gos (home (w (c + 2) ++ 0 :: 0 :: r)) (home (w (c + 1) ++ 0 :: 0 :: bump 15 r)) := by
  have h1 := pass [] (c + 1) 3 [4, 12] r
  have h2 := regain 4 [12] (lev [] (c + 1) (bump 5 r))
  have h3 := pass [] (c + 1) 3 [12] (bump 5 r)
  have h4 := regain 12 [] (lev [] (c + 1) (bump 5 (bump 5 r)))
  have h5 := pass [] (c + 1) 11 [] (bump 5 (bump 5 r))
  have b : bump 5 (bump 5 (bump 5 r)) = bump 15 r := by simp only [bump_bump]
  rw [b] at h5
  exact .trans ⟨_, leave _⟩ (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans ⟨_, arrive _⟩)))))

theorem Gos.refl (c : Conf) : Gos c c := ⟨0, Go.refl c⟩

/-- All the visits of a drain. -/
theorem drain : ∀ (n c : Nat) (r : List Nat),
    Gos (home (w (c + 1 + n) ++ 0 :: 0 :: bump 0 r)) (home (w (c + 1) ++ 0 :: 0 :: bump (15 * n) r))
  | 0, _, _ => .refl _
  | n + 1, c, r => by
    have h1 := visit_one (c + n) (bump 0 r)
    have h2 := drain n c (bump 15 r)
    simp only [bump_bump] at h1 h2
    rw [show c + n + 2 = c + 1 + (n + 1) by omega, show c + n + 1 = c + 1 + n by omega] at h1
    rw [show 15 * n + 15 = 15 * (n + 1) by omega] at h2
    exact h1.trans h2

/-- `n` pairs of words more at the near end. -/
def grow : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, s => s
  | n + 1, s => grow n (more (more s))

/-- All the visits of a build phase, for a list with any number of separators. -/
theorem build : ∀ (n c : Nat) {s : List (Nat × Nat)} (r : List Nat), s ≠ [] →
    Gos (home (lev s (c + 3 * n) (bump 0 r))) (home (lev (grow n s) c (bump (15 * n) r)))
  | 0, _, _, _, _ => .refl _
  | n + 1, c, s, r, hs => by
    have h1 := visit hs (c + 3 * n) (bump 0 r)
    have h2 := build n c (bump 15 r) (more_ne _ (more_ne s hs))
    simp only [bump_bump] at h1 h2
    rw [show 15 * n + 15 = 15 * (n + 1) by omega] at h2
    exact h1.trans h2

/-- With one separator of `j + 1` fours, written out. -/
theorem build_one (n c j k d : Nat) (r : List Nat) :
    Gos (home (w (k + 1) ++ (fours (j + 1) ++ (w (c + 3 * n) ++ 0 :: 0 :: d :: r))))
      (home (w (k + 1 + 2 * n) ++ (fours (j + 1) ++ (w c ++ 0 :: 0 :: (d + 15 * n) :: r)))) := by
  have e : ∀ n k, grow n [(j, k)] = [(j, k + 2 * n)] := by
    intro n; induction n with
    | zero => intro k; rfl
    | succ n ih => intro k; rw [grow, more, more, ih]; congr 2; omega
  have h := build n c (s := [(j, k)]) (d :: r) (by simp)
  rw [e] at h
  simpa only [lev, fw, bump, hd, List.tail_cons, Nat.zero_add, Nat.add_comm (15 * n) d, show k + 2 * n + 1 = k + 1 + 2 * n by omega] using h

end H39050.Phases

import EndTable

/-!
# A far block without words

`far_lev` lets a list of words count passes until the last word of its far end is used up.  Here is what the next passes
do.  A pass over a far end is a `Step`: it does not depend on what stands to the left, so it is the same calculation as an
ending, with an open left end (`Y`).  Nearer words and separators do not change it (`Step.over`).  `ShortTable.lean` has the
rows, and `ShortEnd.lean` the theorem: after at most 4 passes plain words stand at the far end again.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- A pass turns the list U on the right into V. -/
def Step (U V : List Nat) : Prop := ∀ (y : Nat) (l : List Nat), Gos (.A, 1 :: (y + 2) :: l, U) (.C, (y + 1) :: l, 4 :: V)

theorem Far.step {X : Nat → List Nat} {M n : Nat} (h : Far X M) (hn : n < M) : Step (X n) (X (n + 1)) := h n hn

/-- Words and separators in front of a far end do not change its passes. -/
theorem Step.over {U V : List Nat} (h : Step U V) : ∀ s : List (Nat × Nat), Step (fw s U) (fw s V)
  | [], y, l => h y l
  | (j, m) :: s, y, l => by
    have h1 := carry_go (bk ((j, m) :: s)).reverse ((y + 2) :: l) U
      (fun k hk => bk_pos _ k (List.mem_reverse.1 hk))
    rw [← fw_rev, List.reverse_reverse] at h1
    have h2 := h 2 (fours j ++ 6 :: (w m ++ (bk s ++ (y + 2) :: l)))
    have h3 := cross3_go j (6 :: (w m ++ (bk s ++ (y + 2) :: l))) (4 :: V) (by simp)
    rw [rep_snoc j 4 V] at h3
    have h4 : ∀ l s : List Nat, Go (.C, 3 :: 6 :: l, 4 :: s) 35 (.C, 5 :: l, 4 :: 4 :: s) := fun l s =>
      .trans (m := 6) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
        (.trans (m := 2) (one_go rfl rfl) (.trans (m := 4) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl)
        (.trans (m := 2) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))))))
    have h5 := cross5_go m (bk s ++ (y + 2) :: l) (4 :: (fours j ++ V))
    have h6 := walk y l s (w m ++ 4 :: (fours j ++ V))
    refine .trans ⟨_, h1⟩ (.trans ?_ (.trans ⟨_, h3⟩ (.trans ⟨_, h4 _ _⟩ (.trans ⟨_, h5⟩ h6))))
    simpa only [bk, w, fours, List.replicate_succ, List.nil_append, List.cons_append, List.append_assoc] using h2

/-- The same for words right in front of it. -/
theorem Step.words {U V : List Nat} (h : Step U V) (m : Nat) : Step (w m ++ U) (w m ++ V) := by
  intro y l
  cases m with
  | zero => exact h y l
  | succ m =>
    have h1 := carry_go (w (m + 1)) ((y + 2) :: l) U (by simp [w])
    rw [w, List.reverse_replicate] at h1
    exact .trans ⟨_, h1⟩ (.trans (h 4 (w m ++ (y + 2) :: l)) (.trans ⟨_, cross5_go m _ V⟩ (walk y l [] (w m ++ V))))

/-- n passes. -/
inductive Path : Nat → List Nat → List Nat → Prop where
  | nil (U) : Path 0 U U
  | cons {n U V W} : Step U V → Path n V W → Path (n + 1) U W

theorem Path.trans {n m U V W} (h : Path n U V) (k : Path m V W) : Path (n + m) U W := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons a _ ih => rw [Nat.add_right_comm]; exact .cons a (ih k)

theorem Path.map {f : List Nat → List Nat} (hf : ∀ {U V}, Step U V → Step (f U) (f V)) {n U V} (h : Path n U V) :
    Path n (f U) (f V) := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (hf a) ih

theorem Far.path {X : Nat → List Nat} {M : Nat} (h : Far X M) : ∀ n i, i + n ≤ M → Path n (X i) (X (i + n))
  | 0, _, _ => .nil _
  | n + 1, i, hn => .cons (h.step (by omega)) (by
      have := h.path n (i + 1) (by omega); rwa [show i + 1 + n = i + (n + 1) by omega] at this)

/-- A path as a list that counts passes. -/
theorem Path.far {n U W} (h : Path n U W) : ∃ Y : Nat → List Nat, Y 0 = U ∧ Y n = W ∧ Far Y n := by
  induction h with
  | nil U => exact ⟨fun _ => U, rfl, rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | @cons n U V W a _ ih =>
    obtain ⟨Y, h0, h1, h2⟩ := ih
    refine ⟨fun i => match i with | 0 => U | i + 1 => Y i, rfl, h1, fun i hi => ?_⟩
    cases i with
    | zero => show Step U (Y 0); rw [h0]; exact a
    | succ i => exact h2 i (by omega)

/-- Two lists that count passes, one after the other. -/
theorem Far.append {X Y : Nat → List Nat} {M T : Nat} (hX : Far X M) (hY : Far Y T) (e : X M = Y 0) :
    Far (fun i => if i ≤ M then X i else Y (i - M)) (M + T) := by
  intro i hi
  rcases Nat.lt_trichotomy i M with h | h | h
  · simp only [ite_eq_left (Nat.le_of_lt h), ite_eq_left (Nat.succ_le_of_lt h)]; exact hX i h
  · subst h
    simp only [ite_eq_left (Nat.le_refl i), ite_eq_right (Nat.not_succ_le_self i), e, Nat.add_sub_cancel_left]
    exact hY 0 (by omega)
  · simp only [ite_eq_right (Nat.not_le_of_lt h), ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_lt h)),
      show i + 1 - M = i - M + 1 by omega]
    exact hY _ (by omega)

/-! ## Evaluation -/

/-- No number with y. -/
def noY : List It → Bool
  | [] => true
  | .Y _ :: _ => false
  | _ :: s => noY s

theorem den_noY {j k y : Nat} {t : List Nat} : ∀ {p : List It}, noY p = true → den j k y t p = den j k 0 t p
  | [], _ => rfl
  | .Y _ :: _, h => by cases h
  | .n c :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .B c :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .N c :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .Wk :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .W2 :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .Wj :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)
  | .F :: s, h => congrArg (_ ++ ·) (den_noY (p := s) h)

/-- The pass is over: the head goes left from the number it came from. -/
def isBack : Sta → Option (List It × Nat × Nat)
  | (.C, [.Y 1], .n 4 :: p, a, b) => if noY (norm p) then some (norm p, a, b) else none
  | _ => none

def passGo : Nat → Sta → Option (List It × Nat × Nat)
  | 0, _ => none
  | f + 1, s =>
    match isBack s with
    | some r => some r
    | none =>
      match stp true s with
      | none => none
      | some s' => passGo f s'

/-- `n` passes over the list `p`, `X` having made `a + b j` passes already. -/
def chain (f : Nat) : Nat → List It × Nat × Nat → Option (List It × Nat × Nat)
  | 0, r => some r
  | n + 1, (p, a, b) => (passGo f (.A, [.n 1, .Y 2], p, a, b)).bind (chain f n)

variable {j k : Nat} {X : Nat → List Nat} {M : Nat}

theorem passGo_sound (hX : Far X M) {y : Nat} {L : List Nat} {p : List It} {a b : Nat} :
    ∀ (f : Nat) {s : Sta}, passGo f s = some (p, a, b) → s.cnt j ≤ a + b * j ∧ noY p = true ∧
      (a + b * j ≤ M → Gos (denS j k y L X s) (.C, (y + 1) :: L, 4 :: den j k 0 (X (a + b * j)) p))
  | 0, _, h => by cases h
  | f + 1, s, h => by
    unfold passGo at h
    split at h
    · rename_i r hr
      cases h
      unfold isBack at hr
      split at hr
      · split at hr
        · rename_i hn
          cases hr
          refine ⟨Nat.le_refl _, hn, fun _ => ?_⟩
          rw [← den_noY hn, den_norm]; exact Gos.refl _
        · cases hr
      · cases hr
    · split at h
      · cases h
      · rename_i s' h1
        have ⟨h2, h3⟩ := stp_sound (j := j) (k := k) (y := y) (L := L) hX (fun h => by cases h) h1
        have ⟨h4, h5, h6⟩ := passGo_sound (y := y) (L := L) hX f h
        exact ⟨Nat.le_trans h2 h4, h5, fun hM => (h3 (Nat.le_trans h4 hM)).trans (h6 hM)⟩

/-- **Passes over a far end are one evaluation**, for all j, k and every `X` that allows its passes. -/
theorem chain_sound (hX : Far X M) {f : Nat} {p' : List It} {a' b' : Nat} : ∀ (n : Nat) {p : List It} {a b : Nat},
    noY p = true → chain f n (p, a, b) = some (p', a', b') → a + b * j ≤ a' + b' * j ∧
      (a' + b' * j ≤ M → Path n (den j k 0 (X (a + b * j)) p) (den j k 0 (X (a' + b' * j)) p'))
  | 0, p, a, b, _, h => by cases h; exact ⟨Nat.le_refl _, fun _ => .nil _⟩
  | n + 1, p, a, b, hp, h => by
    obtain ⟨⟨q, c, d⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hq := (passGo_sound (j := j) (k := k) (y := 0) (L := []) hX f h1).2.1
    have hc : a + b * j ≤ c + d * j := (passGo_sound (j := j) (k := k) (y := 0) (L := []) hX f h1).1
    have ⟨h4, h5⟩ := chain_sound hX n hq h2
    refine ⟨Nat.le_trans hc h4, fun hM => .cons (fun y l => ?_) (h5 hM)⟩
    have := (passGo_sound (j := j) (k := k) (y := y) (L := l) hX f h1).2.2 (Nat.le_trans h4 hM)
    simp only [denS] at this
    rwa [den_noY hp] at this

/-! ## What a row of the table says -/

/-- The words in front. -/
def dropW : List It → List It
  | .n 6 :: s => dropW s
  | .Wk :: s => dropW s
  | .W2 :: s => dropW s
  | .Wj :: s => dropW s
  | s => s

def cntW (j k : Nat) : List It → Nat
  | .n 6 :: s => cntW j k s + 1
  | .Wk :: s => cntW j k s + k
  | .W2 :: s => cntW j k s + 2 * j
  | .Wj :: s => cntW j k s + j
  | _ => 0

/-- `6^k` is one of them. -/
def hasK : List It → Bool
  | .n 6 :: s => hasK s
  | .Wk :: _ => true
  | _ => false

theorem w_app (a b : Nat) (t : List Nat) : w a ++ (w b ++ t) = w (b + a) ++ t := by
  rw [← List.append_assoc, Nat.add_comm]; congr 1; exact List.replicate_append_replicate

theorem den_drop (j k : Nat) (t : List Nat) (p : List It) : den j k 0 t p = w (cntW j k p) ++ den j k 0 t (dropW p) := by
  fun_induction dropW p with
  | case1 s ih => rw [cntW, ← w_app 1, ← ih]; rfl
  | case2 s ih => rw [cntW, ← w_app, ← ih]; rfl
  | case3 s ih => rw [cntW, ← w_app, ← ih]; rfl
  | case4 s ih => rw [cntW, ← w_app, ← ih]; rfl
  | case5 s h1 h2 h3 h4 =>
    rw [show cntW j k s = 0 by unfold cntW; split <;> first | rfl | (exfalso; simp_all; done)]; rfl

theorem hasK_le (j k : Nat) : ∀ (p : List It), hasK p = true → k ≤ cntW j k p
  | .n 6 :: s, h => Nat.le_succ_of_le (hasK_le j k s h)
  | .Wk :: s, _ => Nat.le_add_left ..
  | [], h => by cases h
  | .n 0 :: _, h | .n 1 :: _, h | .n 2 :: _, h | .n 3 :: _, h | .n 4 :: _, h | .n 5 :: _, h | .n (_ + 7) :: _, h => by cases h
  | .B _ :: _, h | .N _ :: _, h | .Y _ :: _, h | .W2 :: _, h | .Wj :: _, h | .F :: _, h => by cases h

/-- Words, and then nothing or two empty blocks. -/
def plain (p : List It) : Bool :=
  hasK p && match dropW p with
    | [] => true
    | .n 0 :: .n 0 :: _ => true
    | _ => false

/-- `n` passes turn `s` into `p`, and `X` makes `a + b j` of its passes. -/
structure Row where
  s : List It
  n : Nat
  p : List It
  a : Nat
  b : Nat

def Row.good (e : Row) : Bool :=
  noY e.s && plain e.p && decide (e.n ≤ 4) && decide (e.a ≤ 15) && decide (e.b ≤ 1) &&
    chain 900 e.n (e.s, 0, 0) == some (e.p, e.a, e.b)

/-- The separator at the far end: 4 or 4 4. -/
def sepI (d : Bool) : List It := if d then [.n 4, .n 4] else [.n 4]

/-- The row for a separator, a barrier or none, and a remainder mod 12. -/
def fitsS (d b : Bool) (s : Nat) : Option Row → Bool
  | none => false
  | some e => (List.range 7).any fun h => (List.range 5).any fun q =>
      e.s == ns h 6 ++ .Wk :: (sepI d ++ .n 0 :: .n 0 :: .B (12 * q + s) :: bar b)

theorem words_path (c : Nat) : ∀ (T : Nat) (r : List Nat), ∃ Z, Path T (w (c + T) ++ 0 :: 0 :: r) Z
  | 0, _ => ⟨_, .nil _⟩
  | T + 1, r => have ⟨Z, h⟩ := words_path c T (bump 5 r); ⟨Z, .cons (fun y l => pass [] (c + T) y l r) h⟩

/-- What a plain far end allows: as many passes as it has words, when `X` allows that many. -/
theorem plain_path (hX : Far X M) {p : List It} (hp : plain p = true) {T c : Nat} (hT : T ≤ k) (hM : c + T ≤ M) :
    ∃ Z, Path T (den j k 0 (X c) p) Z := by
  unfold plain at hp
  simp only [Bool.and_eq_true] at hp
  have hk := hasK_le j k p hp.1
  rw [den_drop]
  split at hp
  · rename_i h
    rw [h]
    exact ⟨_, (hX.path T c hM).map (f := fun U => w (cntW j k p) ++ U) fun h => h.words _⟩
  · rename_i s h
    rw [h, show cntW j k p = cntW j k p - T + T by omega]
    exact words_path _ T _
  · exact absurd hp.2 (by simp)

end H39050.Endings

import TwoTogether
import TwoWalls

/-!
# Two walls become one at the right end

A wall that goes over tokens 1 leaves `0 2 0 2 ... 0 2 0 0 0 1`.  Two walls that leave together do not both pass the mark `0 0 0 1`
(`no_two_after_wall`).  Here is what happens instead: **one of the two is lost**, and the other goes on alone.

* `right_line`: two walls that lie in line with the pairs `0 2` leave `0 2 ... 0 2 0 0 0 1`, and one wall goes on.
* `other_line`: in the other line they leave `0 2 ... 0 2 3 0 0 0 0`, and one wall goes on.
* **`clean_again`**: in the right line the end is clean when the wall that is left has gone over it.  From then on `stays_clean` holds.
* `still_dirty`: in the other line it is not: a wall has a bad place in front of it in both lines.
-/

namespace H124153

open TM Piece

/-- `k` pairs `0 2`. -/
def zeroTwo : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: 2 :: zeroTwo k

theorem next_after (l : List Nat) {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) (i : Nat) : Next (app (tT l) (X i)) (app (tT l) (X (i + 1))) :=
  next_tokens l (hX i)

theorem apart_moves : ∀ (k : Nat) (l : List Nat), Moves2 (.apart 1 2) (zeroTwo k ++ l) (zeroTwo k) (.apart 1 2) l
  | 0, l => .none _ l
  | k + 1, l => .more (.apartEmpty 1 1 2 _) (apart_moves k l)

theorem both_moves : ∀ (k : Nat) (l : List Nat), Moves2 .both (0 :: (zeroTwo k ++ l)) (zeroTwo k) .both (0 :: l)
  | 0, _ => .none _ _
  | k + 1, l => .more (.full 0 0 0 _) (both_moves k l)

theorem more_moves {p p' p'' : Pair} {l l' l'' out out' : List Nat} (h : Moves2 p l out p' l') (h' : Moves2 p' l' out' p'' l'') :
    Moves2 p l (out ++ out') p'' l'' := by
  induction h with
  | none => exact h'
  | more m _ ih => rw [List.append_assoc]; exact .more m (ih h')

theorem zeroTwo_last (l : List Nat) : ∀ k, zeroTwo k ++ 0 :: 2 :: l = zeroTwo (k + 1) ++ l
  | 0 => rfl
  | k + 1 => congrArg (0 :: 2 :: ·) (zeroTwo_last l k)

/-- **In the right line**: `X` is any rest of the tape.  The two walls leave the tokens as one wall would have found them, and one wall goes on. -/
theorem right_line (k : Nat) {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) :
    ∃ V n j, Fronts 2 (app (tT (zeroTwo (k + 2) ++ [0, 0, 0, 1, 1])) (X 0)) V ∧
      Nexts n V (app (tT (zeroTwo (k + 2) ++ [0, 0, 0, 1])) (app wall (app (tT [0]) (X j)))) := by
  let L := zeroTwo k ++ [0, 0, 0, 1, 1]
  have f (l : List Nat) (i : Nat) : Front (app (tT (0 :: 2 :: l)) (X i)) (ahead 2 (app (tT l) (X (i + 1)))) := by
    have := front_none 2 (R := app (tT (2 :: l)) (X i)) (Z := app (tT l) (X (i + 1))) (by
      rw [← tokens_cons]; exact next_after (2 :: l) hX i)
    rwa [← tokens_cons] at this
  have m : Moves2 (.apart 1 2) L (zeroTwo k ++ ([0, 2] ++ ([0, 2, 0, 0] ++ []))) (.one (.ahead 1)) [1] :=
    more_moves (apart_moves k _) (.more (.apartEmpty 1 1 0 _) (.more (.apartMerge 1 1 _) (.none _ _)))
  obtain ⟨n1, j1, h1⟩ := m.sound (X := fun i => X (2 + i)) fun i => hX (2 + i)
  obtain ⟨n2, j2, h2⟩ := (Move.take 1 0 []).sound (X := fun i => X (2 + j1 + i)) fun i => hX (2 + j1 + i)
  refine ⟨_, n1 + n2, 2 + j1 + j2, .succ (f _ 0) (.succ (reg_ahead 1 (f L 1)).front (.zero _)), ?_⟩
  have h := h1.trans (nexts_tokens _ h2)
  rw [← cut_tokens] at h
  have e : (zeroTwo k ++ ([0, 2] ++ ([0, 2, 0, 0] ++ []))) ++ [0, 1] = zeroTwo (k + 2) ++ [0, 0, 0, 1] := by
    rw [← zeroTwo_last, ← zeroTwo_last]; simp
  rw [e] at h
  exact h

/-- **In the other line**: again one wall goes on, but it leaves four tokens 0. -/
theorem other_line (k : Nat) {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) :
    ∃ V n j, Fronts 2 (app (tT (2 :: (zeroTwo k ++ [0, 0, 0, 1, 1, 1, 1]))) (X 0)) V ∧
      Nexts n V (app (tT (zeroTwo (k + 1) ++ [3, 0, 0, 0, 0])) (app wall (app (tT [0]) (X j)))) := by
  have m : Moves2 .both (0 :: (zeroTwo k ++ [0, 0, 0, 1, 1, 1, 1])) (zeroTwo k ++ ([0, 2] ++ [])) (.late 0) [0, 1, 1, 1] :=
    more_moves (both_moves k _) (.more (.emptyFull 0 0 0 0 _) (.none _ _))
  obtain ⟨n1, j1, h1⟩ := m.sound hX
  have hY : ∀ i, Next (X (j1 + i)) (X (j1 + i + 1)) := fun i => hX (j1 + i)
  have visit {R R' : Row} {i j : Nat} (h : trip (unknown fun i => X (j1 + i)) 100 R i = some (R', j)) : Next (R.on (X (j1 + i))) (R'.on (X (j1 + j))) :=
    trip_sound (unknown_sound hY) h
  have v1 := visit (R := [.N 0, .U, tok 0, tok 1, tok 1, tok 1]) (R' := [tok 3, .G 0, tok 1]) (i := 0) (j := 2) rfl
  have v2 := visit (R := [tok 3, .G 0, tok 1]) (R' := [tok 3, tok 0, tok 0, .N 0, tok 1]) (i := 2) (j := 2) rfl
  have v3 := visit (R := [tok 3, tok 0, tok 0, .N 0, tok 1]) (R' := [tok 3, tok 0, tok 0, tok 0, tok 0, .U, tok 0]) (i := 2) (j := 2) rfl
  have f (l : List Nat) : Fronts 2 (app (tT (2 :: l)) (X 0)) (app wall (app wall (app (tT (0 :: l)) (X 0)))) := by
    rw [tokens_cons, tokens_cons]; exact .succ (front_step 1 _) (.succ (front_two 0 _) (.zero _))
  have h2 := nexts_tokens (zeroTwo k ++ ([0, 2] ++ [])) (Nexts.succ v1 (.succ v2 (.succ v3 (.zero _))))
  refine ⟨_, n1 + 3, j1 + 2, f _, ?_⟩
  simp only [tokens_cons 0 [1, 1, 1], tokens_cons 1] at h1
  have h := h1.trans h2
  rw [← zeroTwo_last, show zeroTwo k ++ 0 :: 2 :: [3, 0, 0, 0, 0] = (zeroTwo k ++ ([0, 2] ++ [])) ++ [3, 0, 0, 0, 0] by simp, cut_tokens]
  simp only [tokens_cons 3, tokens_cons 0]
  exact h

/-! ## Clean again, or not -/

theorem shown_behind {n : Nat} {l : List Nat} {c : Nat} {R : Tape} (h : Shown (n + 1) l c R) : ∀ js : List Nat, Shown (n + 1) (js ++ l) c (app (tT js) R)
  | [] => h
  | x :: js => by rw [tokens_cons]; exact Shown.cons n x (shown_behind h js)

theorem in_line_ones (k : Nat) : InLine (List.replicate k 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => trivial
    | k + 3 => exact ⟨fun h => (by cases h), ih (k + 1) (by omega)⟩

/-- One wall in front of a token 0 and tokens 1 at the end. -/
theorem one_wall_left (n m : Nat) : ∃ l c, Shown n (0 :: 2 :: l) (c + 1) (app wall (app (tT [0]) (ones m))) ∧ l.length + 4 = 2 * c ∧ InLine (full l c).tail := by
  have h : Shown (n + 1) (0 :: List.replicate m 1) 0 (app (tT [0]) (ones m)) := by
    have := shown_tokens n (0 :: List.replicate m 1)
    rwa [tokens_cons] at this
  have e : List.replicate m 1 ++ made 0 = 1 :: List.replicate m 1 := List.replicate_succ'.symm
  obtain ⟨l, c, s⟩ := sends _ (Nat.le_refl _) (Nat.zero_le _) (l := List.replicate m 1) (c := 0) (by
    show InLine (List.replicate m 1 ++ [1]); rw [← List.replicate_succ']; exact in_line_ones _)
  exact ⟨l, c, h.wall e s, s.length.2.1, sent_out_of_line s⟩

theorem full_append (js l : List Nat) (c : Nat) : full (js ++ l) c = js ++ full l c := List.append_assoc ..

theorem InLine.two {x y : Nat} {l : List Nat} (h : InLine l) (hx : x ≠ 0) : InLine (x :: y :: l) := by
  cases l with
  | nil => trivial
  | cons z t => exact ⟨fun e => absurd e hx, h⟩

theorem InLine.behind_zeroTwo {l : List Nat} (h : InLine l) : ∀ k, InLine ((zeroTwo k ++ 0 :: l).tail)
  | 0 => h
  | 1 => h.two (by decide)
  | k + 2 => (h.behind_zeroTwo (k + 1)).two (by decide)

/-- **Clean again.**  Two walls that leave together arrive in line with the pairs `0 2` at an end that one wall has gone over.  When they have passed the mark, the tokens `l` stand
there, and a wall may be sent behind the next token, and so on for ever (`stays_clean`). -/
theorem clean_again (N k m : Nat) : ∃ V n Z l c, Fronts 2 (app (tT (zeroTwo (k + 2) ++ [0, 0, 0, 1, 1])) (ones m)) V ∧ Nexts n V Z ∧
    Shown N l c Z ∧ Tidy true l c := by
  obtain ⟨V, n, j, h1, h2⟩ := right_line k (X := fun i => ones (m + i)) fun i => next_ones (m + i)
  obtain ⟨l, c, h3, h4, h5⟩ := one_wall_left (N + 1) (m + j)
  refine ⟨V, n, _, _, _, h1, h2, (shown_behind h3 _).less, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have e : full (0 :: 2 :: l) (c + 1) = 0 :: 2 :: full l c := by simp [full, show 2 ≤ c by omega, show c ≠ 0 by omega]
    show InLine (full (zeroTwo (k + 2) ++ [0, 0, 0, 1] ++ 0 :: 2 :: l) (c + 1)).tail
    rw [full_append, e, List.append_assoc]
    refine InLine.behind_zeroTwo ?_ (k + 2)
    have h : InLine (2 :: full l c) := by
      cases e : full l c with
      | nil => trivial
      | cons y t => rw [e] at h5; exact h5.two (by decide)
    exact ⟨fun _ _ => by decide, h.two (by decide)⟩

/-- **Still dirty.**  In the other line four tokens 0 are left, and a wall that comes next has a bad place in front of it, whichever way the pairs lie. -/
theorem still_dirty (k : Nat) (l : List Nat) (b : Bool) : ¬ Line b (zeroTwo (k + 1) ++ [3, 0, 0, 0, 0] ++ 0 :: l) := by
  have h : ∀ k, ¬ InLine (zeroTwo k ++ 3 :: 0 :: 0 :: 0 :: 0 :: 0 :: l) ∧ ¬ InLine ((zeroTwo (k + 1) ++ 3 :: 0 :: 0 :: 0 :: 0 :: 0 :: l).tail) := by
    intro k
    induction k with
    | zero => exact ⟨fun h => h.2.1 rfl rfl rfl, fun h => h.2.2.1 rfl rfl rfl⟩
    | succ k ih => exact ⟨fun h => ih.1 h.drop, fun h => ih.2 h.drop⟩
  rw [List.append_assoc]
  cases b with
  | false => exact (h (k + 1)).1
  | true => exact (h k).2

#print axioms right_line
#print axioms other_line
#print axioms clean_again
#print axioms still_dirty

end H124153

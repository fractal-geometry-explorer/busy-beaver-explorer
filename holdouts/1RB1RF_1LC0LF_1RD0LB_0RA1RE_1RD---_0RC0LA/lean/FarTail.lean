import Window
import FarEnd2

/-!
# Far ends with a repeated tail

Later epoch starts build far ends `S ++ U^k ++ E` (nearest first) with the unit `U = 3.2 2.1` and the end
`E = 5.2 1.3`. A pass turns at the first group that does not pass; when that group lies before the tail, the tail is
carried along unchanged (`pass_append`). So the moves of such a far end do not depend on `k` until the turn reaches
the first unit.
-/

set_option linter.unusedSimpArgs false

namespace U89727

theorem takeWhile_append_of_not (A T : List Grp) (h : ∃ x ∈ A, isPass x = false) :
    (A ++ T).takeWhile isPass = A.takeWhile isPass := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    by_cases ha : isPass a = true
    · have h' : ∃ x ∈ A, isPass x = false := by
        obtain ⟨x, hx, hx2⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [ha] at hx2
        · exact ⟨x, hx, hx2⟩
      simp [List.takeWhile_cons, ha, ih h']
    · simp [List.takeWhile_cons, ha]

theorem dropWhile_append_of_not (A T : List Grp) (h : ∃ x ∈ A, isPass x = false) :
    (A ++ T).dropWhile isPass = A.dropWhile isPass ++ T ∧ A.dropWhile isPass ≠ [] := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    by_cases ha : isPass a = true
    · have h' : ∃ x ∈ A, isPass x = false := by
        obtain ⟨x, hx, hx2⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [ha] at hx2
        · exact ⟨x, hx, hx2⟩
      simpa [List.dropWhile_cons, ha] using ih h'
    · simp [List.dropWhile_cons, ha]

theorem turn_append (r T : List Grp) (hr : r ≠ []) :
    turn (r ++ T) = (turn r).map (Sum.map (· ++ T) (fun x => (x.1, x.2 ++ T))) := by
  match r, hr with
  | (p, q) :: r', _ =>
    simp only [List.cons_append, turn]
    split
    · simp
    · split <;> simp

theorem pass_append (e : Nat) (A T : List Grp) (hA : ∃ x ∈ A, isPass x = false) :
    pass ⟨e, A ++ T⟩ = (pass ⟨e, A⟩).map (fun f => ⟨f.e, f.gs ++ T⟩) := by
  obtain ⟨hd, hne⟩ := dropWhile_append_of_not A T hA
  unfold pass
  simp only [takeWhile_append_of_not A T hA, hd, turn_append _ T hne]
  split
  · simp
  · cases ht : turn (A.dropWhile isPass) with
    | none => simp
    | some v =>
      cases v with
      | inl out => simp [newEnd]; split <;> simp
      | inr x =>
        obtain ⟨P, r⟩ := x
        simp only [Option.map_some, Sum.map_inr]
        split <;> simp [newEnd] <;> split <;> simp

theorem splitLast_append_single (S : List Grp) (g : Grp) : splitLast (S ++ [g]) = some (S, g) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases S with
    | nil => rfl
    | cons b S => simp only [List.cons_append] at ih ⊢; simp [splitLast, ih]

/-- When every group of `S` passes, the turn is at the `2.1` of the first unit, which merges with its `3.2` into
`3.5`: one unit is eaten. -/
theorem pass_eat (e : Nat) (he : e ≠ 0) (S T : List Grp) (hS : ∀ x ∈ S, isPass x = true) :
    pass ⟨e, S ++ (3, 2) :: (2, 1) :: T⟩ =
      some ⟨(newEnd e (S.flatMap Rs ++ [(3, 5)] ++ T)).1, (newEnd e (S.flatMap Rs ++ [(3, 5)] ++ T)).2⟩ := by
  have h1 : (S ++ (3, 2) :: (2, 1) :: T).takeWhile isPass = S ++ [(3, 2)] := by
    rw [List.takeWhile_append_of_pos hS]; simp [isPass]
  have h2 : (S ++ (3, 2) :: (2, 1) :: T).dropWhile isPass = (2, 1) :: T := by
    rw [List.dropWhile_append_of_pos hS]; simp [isPass]
  unfold pass
  simp only [he, if_false, h1, h2, turn, splitLast_append_single]
  simp [MRs]

end U89727

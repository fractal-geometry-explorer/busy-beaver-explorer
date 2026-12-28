import MovesProof

/-! # From blank tape to the walls of the program

The run is made step by step on lists of cells until the tape is a wall that the program can start from, once from state A
and once from state E (for the mirror image, see `LongTwin.lean`).  `long_run` joins this to the check of `MovesProof.lean`. -/

namespace H36703

open TM

/-- The cells of the blocks of `w`, the nearest first. -/
def cells : List Nat → List Bool
  | [] => []
  | n :: w => List.replicate n true ++ false :: cells w

/-- The wall with the blocks 4c+5 and `w`, at the right end. -/
def startAt (c : Nat) (w : List Nat) : State := ⟨w.foldr push [], c, [], 0, 0, none⟩

theorem app_ones (n : Nat) (l : List Bool) : app (List.replicate n true ++ false :: l) blank = block n (app l blank) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, app_cons, ih]; rfl

theorem app_cells (w : List Nat) : app (cells w) blank = den (w.foldr push []) := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    show app (List.replicate n true ++ false :: cells w) blank = _
    rw [app_ones, ih, List.foldr_cons, push_spec]

/-- After n steps from state q on blank tape the tape is the wall `2, 4c+5, w` with the head behind it (evaluated on lists of cells). -/
def Starts (q : St) (n c : Nat) (w : List Nat) : Prop :=
  (fsteps n (FCfg.blank q)).map (fun d => (d.l ++ [false], d.r, d.st)) = some (cells (2 :: (4 * (c + 1) + 1) :: w), [], .E)

instance (q : St) (n c : Nat) (w : List Nat) : Decidable (Starts q n c w) := by unfold Starts; infer_instance

/-- The steps up to a wall, and the long run after it. -/
theorem long_run {q : St} {n c f m N k : Nat} {w : List Nat} (h₀ : Starts q n c w)
    (hw : solid (startAt c w).T = true) (h : check f m N k (startAt c w) n = true) : ∃ d, steps N (blankCfg q) = some d := by
  refine check_spec h ⟨solid_spec hw, Nat.zero_le _⟩ (ReachGe.of_steps trans ?_)
  unfold Starts at h₀
  cases hd : fsteps n (FCfg.blank q) with
  | none => rw [hd] at h₀; cases h₀
  | some d =>
    obtain ⟨l, r, s⟩ := d
    rw [hd] at h₀
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₀
    obtain ⟨hl, rfl, rfl⟩ := h₀
    have e : app l blank = block 2 (block (4 * (c + 1) + 1) (den (w.foldr push []))) := by
      rw [show app l blank = app (l ++ [false]) blank by rw [← app_app]; exact congrArg (app l) cons_false_blank.symm, hl, app_cells,
        List.foldr_cons, push_spec, List.foldr_cons, push_spec]
    rw [blank_reaches trans hd]
    unfold FCfg.toCfg
    rw [e]
    rfl

/-- The wall after 291058 steps from state A: the blocks behind the first, which is `5`. -/
def wallA : List Nat :=
  [5, 1, 9, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
   5, 1, 5, 1, 5, 1, 5, 1, 5, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 1, 1, 1,
   1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 1, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
   1, 5, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 1, 1, 1, 1, 5, 1]

/-- The wall after 246875 steps from state E: the blocks behind the first, which is `5`. -/
def wallE : List Nat :=
  [5, 1, 9, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 5, 1, 5, 1, 5, 1, 5, 1, 5,
   1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 1, 1, 1, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
   1, 5, 1, 5, 1, 5, 1, 1, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 1, 1, 1, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 6, 1, 1, 1, 9, 1, 9,
   1, 9, 1, 9, 1, 9, 1, 17, 1, 9, 1, 6, 1, 1, 1]

end H36703

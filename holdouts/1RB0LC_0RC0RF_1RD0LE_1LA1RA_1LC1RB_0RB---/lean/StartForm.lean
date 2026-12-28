import TM

/-!
# Tapes as lists, up to blank cells at the end

For comparing the tape of a direct run (a list of cells) with a start form written with blocks: `NestFar.lean` and
`NestFarD.lean`.
-/

namespace H104920

open TM

/-- `n` copies of a word, in front of a list. -/
def reps (n : Nat) (u l : List Bool) : List Bool := (List.replicate n u).flatten ++ l

theorem app_reps (u l : List Bool) (T : Tape) : ∀ n, app (reps n u l) T = rep n u (app l T)
  | 0 => by simp [reps]
  | n + 1 => by
    have h := app_reps u l T n
    simp only [reps] at h
    simp only [reps, List.replicate_succ, List.flatten_cons, rep_succ, List.append_assoc]
    rw [← app_app, h]

/-- Equal up to `false`s at the end of the first list. -/
def sameTape : List Bool → List Bool → Bool
  | l, [] => l.all (!·)
  | [], _ :: _ => false
  | a :: l, b :: m => a == b && sameTape l m

/-- Such lists spell the same tape. -/
theorem sameTape_app : ∀ {l m : List Bool}, sameTape l m = true → app l blank = app m blank
  | [], [], _ => rfl
  | a :: l, [], h => by
    simp only [sameTape, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1, app_cons, sameTape_app (l := l) (m := []) (by simpa [sameTape] using h.2)]
    exact cons_false_blank
  | [], _ :: _, h => by simp [sameTape] at h
  | a :: l, b :: m, h => by
    simp only [sameTape, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, app_cons, app_cons, sameTape_app h.2]

end H104920

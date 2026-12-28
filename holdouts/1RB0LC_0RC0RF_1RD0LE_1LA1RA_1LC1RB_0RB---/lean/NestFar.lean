import NestRun

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: no halt in the first 10^6825 steps

The run from blank tape is at the start form of the cycle after 9,106,450 steps (`start_at`).  From there `nestRun`
(`NestRun.lean`) makes 40,000 cycles.  Both are evaluated by `native_decide` with compiled code loaded, in about
8 minutes (`check_far.sh`, not part of `check.sh`).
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

/-- The start form after 9,106,450 steps as lists, up to blank cells at both ends. -/
def startL : List Bool := [true, false, true, true] ++ reps 189 [false, true, true, true] []
def startR : List Bool :=
  [false, false, true, true, true, false] ++ reps 633 w ([false] ++ reps 14 w [false, true, false, false, true, true])

/-- Equal up to `false`s at the end of the first list. -/
def sameTape : List Bool → List Bool → Bool
  | l, [] => l.all (!·)
  | [], _ :: _ => false
  | a :: l, b :: m => a == b && sameTape l m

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

theorem start_run : (fsteps 9106450 (FCfg.blank .A)).any
    (fun c => sameTape c.l startL && sameTape c.r startR && decide (c.st = .B)) = true := by
  native_decide

/-- The run from blank tape is at a start form after 9,106,450 steps. -/
theorem start_at : steps 9106450 init = some (startOf (eT 14 4)) := by
  have h := start_run
  cases e : fsteps 9106450 (FCfg.blank .A) with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine (blank_reaches trans e).trans ?_
    unfold FCfg.toCfg
    rw [sameTape_app h1, sameTape_app h2, h3, startL, startR, ← app_app, ← app_app, app_reps, app_reps, ← app_app,
      app_reps]
    rfl

/-- A bound that `nestRun` gives for the cycles from there holds for the run from blank tape. -/
theorem no_halt_of {N e k : Nat} (h : (nestRun e (cycles k) 14 4 0).any (fun b => decide (N ≤ b)) = true) :
    ∃ c, steps N init = some c := by
  cases e' : nestRun e (cycles k) 14 4 0 with
  | none => rw [e'] at h; cases h
  | some b =>
    rw [e'] at h
    simp only [Option.any_some, decide_eq_true_eq] at h
    obtain ⟨m, c, hm, hs⟩ := far_sound (by omega) e'
    obtain ⟨d, hd⟩ := Nat.le.dest (show N ≤ 9106450 + m by omega)
    exact steps_le trans (hd ▸ steps_seq trans start_at hs)

theorem far_run : (nestRun 1000000 (cycles 39999) 14 4 0).any (fun b => decide (10 ^ 6825 ≤ b)) = true := by
  native_decide

/-- No halt in the first 10^6825 steps. -/
theorem no_halt_far : ∃ c, steps (10 ^ 6825) init = some c := no_halt_of far_run

end H104920

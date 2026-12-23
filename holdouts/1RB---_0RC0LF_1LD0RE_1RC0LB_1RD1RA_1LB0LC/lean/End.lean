import Ext

/-! # The step that finishes the counter

The three steps of `Trip.lean` and `Ext.lean` when the counter is a single `001`. The turn at the right end works
the same with one `001` and with none (`turn_one`, `turn_zero` in `TripRules2.lean`), so the double round trip
still returns to the boundary, now with nothing after the last entry (`tripEnd`): no `0 1`, no counter.
The three proofs are the proofs of those steps with the two turns exchanged. -/

namespace H29687

open TM

/-- The end of the swept-back list when one `001` was left: `(100100)^r 1 0 1`. -/
def Rt1 (r : Nat) : Tape := rep r [true, false, false, true, false, false] (cons true (cons false (cons true blank)))
/-- The same when none was left: `(100100)^r 1`. -/
def Rt0 (r : Nat) : Tape := rep r [true, false, false, true, false, false] (cons true blank)

theorem app00100_Rt1 (r : Nat) :
    app [false, false, true, false, false] (Rt1 r) = rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)) := by
  show cons false (cons false (cons true (cons false (cons false (rep r [true, false, false, true, false, false] _))))) = _
  rw [r00100, ← rep_app_comm]; rfl

theorem app00100_Rt0 (r : Nat) :
    app [false, false, true, false, false] (Rt0 r) = rep (r + 1) [false, false, true, false, false, true] blank := by
  show cons false (cons false (cons true (cons false (cons false (rep r [true, false, false, true, false, false] _))))) = _
  rw [r00100, ← rep_app_comm]; rfl

/-- The boundary shape with nothing after the last entry. -/
def tripEnd (y q r : Nat) (ts : List Nat) (L : Tape) : Config :=
  ⟨cons true (cons true L), cons false (cons true (rep y [false, false, true, false, false, true] (cons false (cons false
    (cons true (cons false (cons false (cons false (cons true (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] blank)))))))))))), .B⟩

theorem round_trip_one (y q r : Nat) (ts : List Nat) (L : Tape) :
    ∃ k, steps k (tripStart y q r ts L (cons false (cons false (cons true blank)))) =
      some ⟨app [true, false, true] (front y L), UB (sq hE (q :: ts) (Rt1 r)), .D⟩ := by
  obtain ⟨n1, h1⟩ := trip_right y q r ts L (cons false (cons false (cons true blank)))
  have h2 := turn_one r (sqr gE ts (gE q (front y L)))
  obtain ⟨n3, h3⟩ := trip_left y q ts L (Rt1 r)
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

theorem pass_zero (Lf : Tape) (q r : Nat) (ts : List Nat) :
    ∃ k, steps k ⟨gE q Lf, UR (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))), .D⟩ =
      some ⟨app [true, false, true] Lf, UB (sq hE (q :: ts) (Rt0 r)), .D⟩ := by
  obtain ⟨n1, h1⟩ := seqRU fE gE UR .D entry_block ts (gE q Lf)
    (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))
  have h2 := turn_zero r (sqr gE ts (gE q Lf))
  obtain ⟨n3, h3⟩ := sweep_left Lf q ts (Rt0 r)
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

theorem end_step_x (x y q r : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Lx x L1) (cons false (cons false (cons true blank)))) =
      some (tripEnd (x + 1) y r (q :: ts) (cons false (cons true (cons true L1)))) := by
  -- the first kind
  obtain ⟨k1, h1⟩ := round_trip_one y q r ts (Lx x L1)
  -- the turn near the boundary
  have h2 := turn_t x y L1 (sq hE (q :: ts) (Rt1 r))
  -- the start of the second kind
  have h3 := a_start x y (cons false (cons true (cons true L1)))
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))
  obtain ⟨k4, h4⟩ := pass_zero (Lfa x (cons false (cons true (cons true L1)))) y r (q :: ts)
  have h5 := a_arrive x (cons false (cons true (cons true L1)))
    (sq hE (y :: q :: ts) (Rt0 r))
  -- glue: the end of each piece is the start of the next, up to re-bracketing
  have e2 : steps (18 * x + 6 * y + 34) ⟨app [true, false, true] (front y (Lx x L1)),
      UB (sq hE (q :: ts) (Rt1 r)), .D⟩ =
      some ⟨cons true (cons true (cons false (cons true (cons true L1)))), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))))))))))))), .B⟩ := by
    refine h2.trans ?_
    have ea := app00100_sq (q :: ts) (Rt1 r)
    rw [app00100_Rt1] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    simp only [sq_cons]
    rw [ea]
    simp only [r0, r001, rep_succ, app_cons, app_nil]
  have e3 : steps (6 * x + 18 * y + 30) ⟨cons true (cons true (cons false (cons true (cons true L1)))), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))))))))))))), .B⟩ =
      some ⟨gE y (Lfa x (cons false (cons true (cons true L1)))), UR (sq fE (q :: ts) (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))), .D⟩ := h3
  have e5 : steps (6 * x + 9) ⟨app [true, false, true] (Lfa x (cons false (cons true (cons true L1)))),
      UB (sq hE (y :: q :: ts) (Rt0 r)), .D⟩ =
      some (tripEnd (x + 1) y r (q :: ts) (cons false (cons true (cons true L1)))) := by
    refine h5.trans ?_
    have ea := app00100_sq (y :: q :: ts) (Rt0 r)
    rw [app00100_Rt0] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    unfold tripEnd
    simp only [sq_cons]
    rw [ea]
    simp only [r001, rep_succ, app_cons, app_nil]
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 e2) e3) h4) e5⟩
  omega

theorem end_step_z (x y q r : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Lz x L1) (cons false (cons false (cons true blank)))) =
      some (tripEnd (x + 1) y r (q :: ts) (cons true L1)) := by
  obtain ⟨k1, h1⟩ := round_trip_one y q r ts (Lz x L1)
  have h2 := turn_z x y L1 (sq hE (q :: ts) (Rt1 r))
  have h3 := a_start x y (cons true L1)
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))
  obtain ⟨k4, h4⟩ := pass_zero (Lfa x (cons true L1)) y r (q :: ts)
  have h5 := a_arrive x (cons true L1)
    (sq hE (y :: q :: ts) (Rt0 r))
  have e2 : steps (18 * x + 6 * y + 34) ⟨app [true, false, true] (front y (Lz x L1)),
      UB (sq hE (q :: ts) (Rt1 r)), .D⟩ =
      some ⟨cons true (cons true (cons true L1)), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))))))))))))), .B⟩ := by
    refine h2.trans ?_
    have ea := app00100_sq (q :: ts) (Rt1 r)
    rw [app00100_Rt1] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    simp only [sq_cons]
    rw [ea]
    simp only [r0, r001, rep_succ, app_cons, app_nil]
  have e3 : steps (6 * x + 18 * y + 30) ⟨cons true (cons true (cons true L1)), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))))))))))))), .B⟩ =
      some ⟨gE y (Lfa x (cons true L1)), UR (sq fE (q :: ts) (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))), .D⟩ := h3
  have e5 : steps (6 * x + 9) ⟨app [true, false, true] (Lfa x (cons true L1)),
      UB (sq hE (y :: q :: ts) (Rt0 r)), .D⟩ =
      some (tripEnd (x + 1) y r (q :: ts) (cons true L1)) := by
    refine h5.trans ?_
    have ea := app00100_sq (y :: q :: ts) (Rt0 r)
    rw [app00100_Rt0] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    unfold tripEnd
    simp only [sq_cons]
    rw [ea]
    simp only [r001, rep_succ, app_cons, app_nil]
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 e2) e3) h4) e5⟩
  omega

theorem end_step_e (y q r : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Le L1) (cons false (cons false (cons true blank)))) =
      some (tripEnd 0 y r (q :: ts) (cons true L1)) := by
  obtain ⟨k1, h1⟩ := round_trip_one y q r ts (Le L1)
  have h2 := turn_e y L1 (sq hE (q :: ts) (Rt1 r))
  have h3 := start0 y (cons true L1)
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank)))))
  obtain ⟨k3, h3b⟩ := entry_block q (G0 y (cons true L1)) (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank))))
  obtain ⟨k4, h4⟩ := pass_zero (G0 y (cons true L1)) q r ts
  have h5 := arrive0 y (cons true L1)
    (sq hE (q :: ts) (Rt0 r))
  have e2 : steps (6 * y + 16) ⟨app [true, false, true] (front y (Le L1)),
      UB (sq hE (q :: ts) (Rt1 r)), .D⟩ =
      some ⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true (cons true
        (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank))))))))))))))), .B⟩ := by
    refine h2.trans ?_
    have ea := app00100_sq (q :: ts) (Rt1 r)
    rw [app00100_Rt1] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    simp only [sq_cons]
    rw [ea]
    simp only [r0, r001, rep_succ, app_cons, app_nil]
  have e3 : steps (18 * y + 24) ⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true (cons true
        (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank))))))))))))))), .B⟩ =
      some ⟨G0 y (cons true L1), UR (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true blank))))), .D⟩ := h3
  have e5 : steps (6 * y + 13) ⟨app [true, false, true] (G0 y (cons true L1)),
      UB (sq hE (q :: ts) (Rt0 r)), .D⟩ =
      some (tripEnd 0 y r (q :: ts) (cons true L1)) := by
    refine h5.trans ?_
    have ea := app00100_sq (y :: q :: ts) (Rt0 r)
    rw [app00100_Rt0] at ea
    show some (⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true
      (cons false (cons false (cons false (cons true (app [false, false, true, false, false]
        (sq hE (y :: q :: ts) (Rt0 r))))))))))), .B⟩ : Config) = _
    rw [ea]
    rfl
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 e2) e3) h3b) h4) e5⟩
  omega

end H29687

import Trip
import TripRules2

/-! # The conveyor step next to 0-entries, and the step at a block of 0-entries

`conveyor_step` (`Trip.lean`) needs at least two `110` in the complemented entry before the carried one. Two more
cases of the same double round trip, for a list of any length:

* `conveyor_step_z`: the carried entry `1110 (110)^(2x+1)` is preceded by two 0-entries `1110 1110`. Both are used
  up and `1` is left before the boundary `1 1`.
* `ext_step`: nothing is left to carry; left of the boundary `1 1` stands `1110 1`. The `1110` is used up, the new
  front entry is a single `001`, and the old front becomes an entry as before.

In both the old front `a^(2y+1)` becomes the entry `a^(2y+2)` and the counter loses two `001`, as in
`conveyor_step`, so the three steps chain. -/

namespace H29687

open TM

/-- Left of the boundary: `L1 1110 1110 110 (110110)^x`, the carried entry after two 0-entries. -/
def Lz (x : Nat) (L1 : Tape) : Tape :=
  rep x [false, true, true, false, true, true] (app [false, true, true, false, true, true, true, false, true, true, true] L1)

/-- **The conveyor step next to two 0-entries.** -/
theorem conveyor_step_z_pos (x y q r n : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Lz x L1) (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) =
      some (tripStart (x + 1) y r (q :: ts) (cons true L1)
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
  obtain ⟨k1, h1⟩ := round_trip_odd y q r (n + 1) ts (Lz x L1)
  have h2 := turn_z x y L1 (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))))
  have h3 := a_start x y (cons true L1)
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
      (rep (n + 2) [false, false, true, false, false, true] blank))))))
  obtain ⟨k4, h4⟩ := pass_even (Lfa x (cons true L1)) y r (n + 1) (q :: ts)
  have h5 := a_arrive x (cons true L1)
    (sq hE (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank)))
  have e2 : steps (18 * x + 6 * y + 34) ⟨app [true, false, true] (front y (Lz x L1)),
      UB (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))))), .D⟩ =
      some ⟨cons true (cons true (cons true L1)), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank))))))))))))))))), .B⟩ := by
    refine h2.trans ?_
    have ea := app00100_sq (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))))
    rw [app00100_Rt] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    simp only [sq_cons]
    rw [ea]
    simp only [r0, r001, rep_succ, app_cons, app_nil]
  have e3 : steps (6 * x + 18 * y + 30) ⟨cons true (cons true (cons true L1)), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank))))))))))))))))), .B⟩ =
      some ⟨gE y (Lfa x (cons true L1)), UR (sq fE (q :: ts) (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank))))), .D⟩ := h3
  have e5 : steps (6 * x + 9) ⟨app [true, false, true] (Lfa x (cons true L1)),
      UB (sq hE (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank))), .D⟩ =
      some (tripStart (x + 1) y r (q :: ts) (cons true L1)
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
    refine h5.trans ?_
    have ea := app00100_sq (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank))
    rw [app00100_Rt] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    unfold tripStart
    simp only [sq_cons]
    rw [ea]
    simp only [r001, rep_succ, app_cons, app_nil]
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 e2) e3) h4) e5⟩
  omega

/-- Left of the boundary when nothing is left to carry: `L1 1110 1`. -/
def Le (L1 : Tape) : Tape := cons true (cons false (cons true (cons true (cons true L1))))

/-- The left side after `start0`: `L 1 1 0011011101 (101101)^y`, nearest cell first. -/
def G0 (y : Nat) (L : Tape) : Tape :=
  rep y [true, false, true, true, false, true] (app [true, false, true, true, true, false, true, true, false, false, true, true] L)

/-- **The step at a block of 0-entries**: one `1110` is used up and the new front entry is a single `001`. -/
theorem ext_step_pos (y q r n : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Le L1) (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) =
      some (tripStart 0 y r (q :: ts) (cons true L1)
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
  obtain ⟨k1, h1⟩ := round_trip_odd y q r (n + 1) ts (Le L1)
  have h2 := turn_e y L1 (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))))
  have h3 := start0 y (cons true L1)
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
      (rep (n + 2) [false, false, true, false, false, true] blank))))))
  obtain ⟨k3, h3b⟩ := entry_block q (G0 y (cons true L1)) (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
      (rep (n + 2) [false, false, true, false, false, true] blank)))))
  obtain ⟨k4, h4⟩ := pass_even (G0 y (cons true L1)) q r (n + 1) ts
  have h5 := arrive0 y (cons true L1)
    (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank)))
  have e2 : steps (6 * y + 16) ⟨app [true, false, true] (front y (Le L1)),
      UB (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))))), .D⟩ =
      some ⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true (cons true
        (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank)))))))))))))))), .B⟩ := by
    refine h2.trans ?_
    have ea := app00100_sq (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))))
    rw [app00100_Rt] at ea
    simp only [sq_cons, app_cons, app_nil] at ea
    simp only [sq_cons]
    rw [ea]
    simp only [r0, r001, rep_succ, app_cons, app_nil]
  have e3 : steps (18 * y + 24) ⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true (cons true
        (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank)))))))))))))))), .B⟩ =
      some ⟨G0 y (cons true L1), UR (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank)))))), .D⟩ := h3
  have e5 : steps (6 * y + 13) ⟨app [true, false, true] (G0 y (cons true L1)),
      UB (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank))), .D⟩ =
      some (tripStart 0 y r (q :: ts) (cons true L1)
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
    refine h5.trans ?_
    have ea := app00100_sq (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank))
    rw [app00100_Rt] at ea
    show some (⟨cons true (cons true (cons true L1)), cons false (cons true (cons false (cons false (cons true
      (cons false (cons false (cons false (cons true (app [false, false, true, false, false]
        (sq hE (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank)))))))))))), .B⟩ : Config) = _
    rw [ea, r001]
    rfl
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 e2) e3) h3b) h4) e5⟩
  omega

end H29687

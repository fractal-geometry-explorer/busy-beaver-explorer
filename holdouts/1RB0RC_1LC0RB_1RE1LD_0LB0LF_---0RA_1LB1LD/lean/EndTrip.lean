import Machine

/-!
# The trip to the right end

Right of the soup the tape is a clean zone `(101)^n` followed by the end word `T = 01101010101101` and blank tape.
When the head enters the zone from the left in state A, it crosses the zone, extends the tape by five cells, and comes
back in state B to the cell it came from, leaving `01 (101)^(n+1) T`: the zone has one more copy, and the two cells
`01` in front of it are where the soup meets it next time.  This holds for every `n` and every tape left of the zone,
and no step of the trip halts.  In the run from blank tape every entry into the zone that reaches 40 cells from the
end is such an entry (34,364 of them in the first 3·10^10 steps), so the machine can only halt if the soup eats the
whole zone.
-/

namespace H120990

open TM

/-- The end word `T = 01101010101101`. -/
def endT : List Bool :=
  [false, true, true, false, true, false, true, false, true, false, true, true, false, true]

/-- A crosses the zone, turning each `101` into `010`. -/
theorem trip_right (n : Nat) (L R : Tape) :
    steps (n * 3) ⟨L, rep n [true, false, true] R, .A⟩ = some ⟨rep n [false, true, false] L, R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 3 ⟨app [] L, app [true, false, true] R, .A⟩ =
      some ⟨app [] (app [false, true, false] L), R, .A⟩ := fun _ _ => rfl
  exact cross_r trans c0 n L R

set_option maxRecDepth 100000 in
/-- The end: from A on `T` and blank tape, 151 steps later B stands on the cell left of `T`, and the tape from there
on reads `01 101 T`.  The head never reads a cell left of `T` before the last step. -/
theorem trip_end (L : Tape) :
    steps 151 ⟨L, app endT blank, .A⟩ =
      some ⟨tail L, cons (L 0) (app [false, true] (app [true, false, true] (app endT blank))), .B⟩ := rfl

/-- B goes back over the crossed zone, turning each `010` into `011` (grouped as `001` blocks behind a `0`). -/
theorem trip_left (m : Nat) (L R : Tape) :
    steps (m * 3) ⟨rep m [true, false, false] L, app [false] R, .B⟩ =
      some ⟨L, app [false] (rep m [false, true, true] R), .B⟩ := by
  have c0 : ∀ L R : Tape, steps 3 ⟨app [true, false, false] L, app [false] R, .B⟩ =
      some ⟨L, app [false] (app [false, true, true] R), .B⟩ := fun _ _ => rfl
  exact cross_l trans c0 m L R

/-- **The trip.** `x A> (101)^n T` becomes `B> x 01 (101)^(n+1) T` in `6n + 151` steps, for every `n`, every cell `x`
and every tape left of it. -/
theorem trip (n : Nat) (x : Bool) (L : Tape) :
    steps (6 * n + 151) ⟨cons x L, rep n [true, false, true] (app endT blank), .A⟩ =
      some ⟨L, cons x (app [false, true] (rep (n + 1) [true, false, true] (app endT blank))), .B⟩ := by
  have h1 := trip_right n (cons x L) (app endT blank)
  cases n with
  | zero =>
    have h2 := trip_end (cons x L)
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)
  | succ m =>
    -- the end, with the last crossed copy `010` under the head when it comes back
    have h2 : steps 151 ⟨rep (m + 1) [false, true, false] (cons x L), app endT blank, .A⟩ =
        some ⟨rep m [true, false, false] (app [true, false] (cons x L)),
          app [false] (app [false, true] (app [true, false, true] (app endT blank))), .B⟩ := by
      rw [trip_end]
      have e : rep (m + 1) [false, true, false] (cons x L) =
          cons false (app [true, false] (rep m [false, true, false] (cons x L))) := rfl
      rw [e, rep_rotate m [true, false] [false, true, false] [true, false, false] rfl]
      rfl
    have h3 := trip_left m (app [true, false] (cons x L))
      (app [false, true] (app [true, false, true] (app endT blank)))
    -- the first copy of the zone, then B stands on `x`
    have h4 : steps 3 ⟨app [true, false] (cons x L),
        app [false] (rep m [false, true, true] (app [false, true] (app [true, false, true] (app endT blank)))), .B⟩ =
        some ⟨L, cons x (rep (m + 1) [false, true, true]
          (app [false, true] (app [true, false, true] (app endT blank)))), .B⟩ := rfl
    have h := steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4
    have e : rep (m + 1) [false, true, true] (app [false, true] (app [true, false, true] (app endT blank))) =
        app [false, true] (rep (m + 1 + 1) [true, false, true] (app endT blank)) := by
      rw [← rep_rotate (m + 1) [false, true] [true, false, true] [false, true, true] rfl, rep_app_comm]
    rw [e] at h
    exact steps_congr trans (by omega) h

/-- No step of a trip halts: every shorter run is defined. -/
theorem trip_no_halt (n : Nat) (x : Bool) (L : Tape) (k : Nat) (hk : k ≤ 6 * n + 151) :
    ∃ c, steps k ⟨cons x L, rep n [true, false, true] (app endT blank), .A⟩ = some c := by
  have h := trip n x L
  have e : 6 * n + 151 = k + (6 * n + 151 - k) := by omega
  rw [e] at h
  exact steps_le trans h

end H120990

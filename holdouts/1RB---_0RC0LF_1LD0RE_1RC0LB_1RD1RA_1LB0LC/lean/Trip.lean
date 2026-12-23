import TripRules
import TM.ListFrame

/-! # One conveyor round trip of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, for a list of any length

Right of the boundary the tape is `0 1 a^(2y+1)` (the front entry, odd), then entries `0001 a^(2q+2)` (even), the
last one followed by the counter `0 1 a^n` (a = 001). `round_trip_even` / `round_trip_odd` (by the parity of the
counter) prove for every list of middle entries that the head goes right over all entries (`trip_start`, then
`trip_entry` once per entry, by induction: `seqRU`), turns at the counter, which loses one `001` (`trip_turn_*`),
and sweeps back left over all entries (`trip_back` once per entry: `seqL'` of `TM.ListFrame`) to the cell right of
the front entry, in state D. What the machine does from that point on (the turn near the boundary) is not part of
this file.

The one-block runs are in `TripRules.lean` (from `trip.py`, by `bbtools.symtm.prove`); this file is written by hand. -/

namespace H29687

open TM

/-! ## Blocks -/

/-- Right side: an entry `(001)^(2q+2) 0001`, read from the head. -/
def fE (q : Nat) (R : Tape) : Tape := rep (q + 1) [false, false, true, false, false, true] (app [false, false, false, true] R)
/-- Left side: an entry after the rightward pass, `1011011101 (101101)^q`, nearest cell first. -/
def gE (q : Nat) (L : Tape) : Tape := rep q [true, false, true, true, false, true] (app [true, false, true, true, true, false, true, true, false, true] L)
/-- Left side: the same cells cut differently for the leftward sweep, `1011101101 (101101)^q`. -/
def bE (q : Nat) (L : Tape) : Tape := rep q [true, false, true, true, false, true] (app [true, false, true, true, false, true, true, true, false, true] L)
/-- Right side: an entry after the leftward sweep, `(100100)^q 1000100100`. -/
def hE (q : Nat) (R : Tape) : Tape := rep q [true, false, false, true, false, false] (app [true, false, false, false, true, false, false, true, false, false] R)
/-- The cells carried right, `010011`. -/
def UR (R : Tape) : Tape := app [false, true, false, false, true, true] R
/-- The cells carried left, `11000100100`. -/
def UB (R : Tape) : Tape := app [true, true, false, false, false, true, false, false, true, false, false] R

theorem entry_block (q : Nat) (L R : Tape) : ∃ n, steps n ⟨L, UR (fE q R), .D⟩ = some ⟨gE q L, UR R, .D⟩ :=
  ⟨_, trip_entry q L R⟩

theorem back_block (q : Nat) (L R : Tape) : ∃ n, steps n ⟨bE q L, UB R, .D⟩ = some ⟨L, UB (hE q R), .D⟩ :=
  ⟨_, trip_back q L R⟩

/-- Crossing a list to the right with cells `U` carried ahead of the head. -/
theorem seqRU {α : Type} (f g : α → Tape → Tape) (U : Tape → Tape) (q : St)
    (h : ∀ t L R, ∃ n, steps n ⟨L, U (f t R), q⟩ = some ⟨g t L, U R, q⟩) :
    ∀ (ts : List α) (L R : Tape), ∃ n, steps n ⟨L, U (sq f ts R), q⟩ = some ⟨sqr g ts L, U R, q⟩ := by
  intro ts
  induction ts with
  | nil => intro L R; exact ⟨0, rfl⟩
  | cons t ts ih =>
    intro L R
    obtain ⟨n1, h1⟩ := h t L (sq f ts R)
    obtain ⟨n2, h2⟩ := ih (g t L) R
    exact ⟨_, steps_seq trans h1 h2⟩

/-- `X g(m) 101 = X 101 b(m)`: the two cuts of the left side differ by `101` at the ends. -/
theorem app101_gE (m : Nat) (X : Tape) : app [true, false, true] (gE m X) = bE m (app [true, false, true] X) := by
  unfold gE bE
  rw [rep_rotate m [true, false, true] [true, false, true, true, false, true] [true, false, true, true, false, true] rfl,
    app_app, app_app]; rfl

theorem app101_sqr (ts : List Nat) (X : Tape) :
    app [true, false, true] (sqr gE ts X) = sqr bE ts (app [true, false, true] X) := by
  induction ts generalizing X with
  | nil => rfl
  | cons t ts ih => rw [sqr_cons, ih, app101_gE, ← sqr_cons]

/-- The front left after `trip_start`: `L 1110 (110)^(2y) 1`, nearest cell first. -/
def front (y : Nat) (L : Tape) : Tape := cons true (rep y [false, true, true, false, true, true] (cons false (cons true (cons true (cons true L)))))

/-- The start of a round trip: `L 11 B> 0 1 a^(2y+1) b a^(2q+2) b [a^(2t+2) b for t in ts] a^(2r+2) 0 1 R`. -/
def tripStart (y q r : Nat) (ts : List Nat) (L R : Tape) : Config :=
  ⟨cons true (cons true L), cons false (cons true (rep y [false, false, true, false, false, true] (cons false (cons false
    (cons true (cons false (cons false (cons false (cons true (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true R)))))))))))))), .B⟩

/-- The rightward pass: from the boundary to the last entry, every entry crossed. -/
theorem trip_right (y q r : Nat) (ts : List Nat) (L R : Tape) :
    ∃ n, steps n (tripStart y q r ts L R) = some ⟨sqr gE ts (gE q (front y L)),
      UR (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true R))), .D⟩ := by
  obtain ⟨n1, h1⟩ : ∃ n, steps n (tripStart y q r ts L R) = some ⟨gE q (front y L),
      UR (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true R)))), .D⟩ :=
    ⟨18 * q + 18 * y + 41, by
      simp only [tripStart, fE, gE, front, UR, app_cons, app_nil]
      exact trip_start q y L _⟩
  obtain ⟨n2, h2⟩ := seqRU fE gE UR .D entry_block ts (gE q (front y L))
    (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true R)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- The leftward sweep over the crossed entries, after the turn. -/
theorem trip_left (y q : Nat) (ts : List Nat) (L R : Tape) :
    ∃ n, steps n ⟨app [true, false, true] (sqr gE ts (gE q (front y L))), UB R, .D⟩ =
      some ⟨app [true, false, true] (front y L), UB (sq hE (q :: ts) R), .D⟩ := by
  rw [app101_sqr, app101_gE]
  have h := seqL' trans bE hE UB .D back_block (q :: ts) (app [true, false, true] (front y L)) R
  simpa [sqr_cons] using h

/-- One round trip at an even counter `(001)^(2n+2)`: for every list of middle entries, the head goes right over all
entries, the counter loses one `001`, and the head comes back left to the front entry. -/
theorem round_trip_even (y q r n : Nat) (ts : List Nat) (L : Tape) :
    ∃ k, steps k (tripStart y q r ts L (rep (n + 1) [false, false, true, false, false, true] blank)) =
      some ⟨app [true, false, true] (front y L), UB (sq hE (q :: ts) (rep r [true, false, false, true, false, false]
        (cons true (cons false (cons true (cons false (cons false (cons true (rep n [false, false, true, false, false, true] blank))))))))), .D⟩ := by
  obtain ⟨n1, h1⟩ := trip_right y q r ts L (rep (n + 1) [false, false, true, false, false, true] blank)
  have h2 := trip_turn_even n r (sqr gE ts (gE q (front y L)))
  obtain ⟨n3, h3⟩ := trip_left y q ts L (rep r [true, false, false, true, false, false]
        (cons true (cons false (cons true (cons false (cons false (cons true (rep n [false, false, true, false, false, true] blank))))))))
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- The same at an odd counter `(001)^(2n+3)`. -/
theorem round_trip_odd (y q r n : Nat) (ts : List Nat) (L : Tape) :
    ∃ k, steps k (tripStart y q r ts L (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) =
      some ⟨app [true, false, true] (front y L), UB (sq hE (q :: ts) (rep r [true, false, false, true, false, false]
        (cons true (cons false (cons true (cons false (cons false (cons true (rep n [false, false, true, false, false, true]
          (cons false (cons false (cons true blank)))))))))))), .D⟩ := by
  obtain ⟨n1, h1⟩ := trip_right y q r ts L (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))
  have h2 := trip_turn_odd n r (sqr gE ts (gE q (front y L)))
  obtain ⟨n3, h3⟩ := trip_left y q ts L (rep r [true, false, false, true, false, false]
        (cons true (cons false (cons true (cons false (cons false (cons true (rep n [false, false, true, false, false, true]
          (cons false (cons false (cons true blank)))))))))))
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩


/-! ## The other kind of round trip, and one whole conveyor step -/

/-- The left after the sweep, in general: `trip_left` for any tape left of the first entry. -/
theorem sweep_left (Lf : Tape) (q : Nat) (ts : List Nat) (R : Tape) :
    ∃ n, steps n ⟨app [true, false, true] (sqr gE ts (gE q Lf)), UB R, .D⟩ =
      some ⟨app [true, false, true] Lf, UB (sq hE (q :: ts) R), .D⟩ := by
  rw [app101_sqr, app101_gE]
  have h := seqL' trans bE hE UB .D back_block (q :: ts) (app [true, false, true] Lf) R
  simpa [sqr_cons] using h

/-- The tail left by a turn at the counter: the last entry `(100100)^r 101001` and the counter. -/
def Rt (r : Nat) (C : Tape) : Tape := rep r [true, false, false, true, false, false] (app [true, false, true, false, false, true] C)

/-- A pass right over all entries, the turn at an even counter, and the sweep back, from any left `Lf`. -/
theorem pass_even (Lf : Tape) (q r n : Nat) (ts : List Nat) :
    ∃ k, steps k ⟨gE q Lf, UR (sq fE ts (rep (r + 1) [false, false, true, false, false, true]
        (cons false (cons true (rep (n + 1) [false, false, true, false, false, true] blank))))), .D⟩ =
      some ⟨app [true, false, true] Lf, UB (sq hE (q :: ts) (Rt r (rep n [false, false, true, false, false, true] blank))), .D⟩ := by
  obtain ⟨n1, h1⟩ := seqRU fE gE UR .D entry_block ts (gE q Lf)
    (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true (rep (n + 1) [false, false, true, false, false, true] blank))))
  have h2 := trip_turn_even n r (sqr gE ts (gE q Lf))
  obtain ⟨n3, h3⟩ := sweep_left Lf q ts (Rt r (rep n [false, false, true, false, false, true] blank))
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-! Re-bracketings of the right side. -/

theorem r001 (n : Nat) (s : Tape) : cons false (cons false (cons true (rep n [false, false, true, false, false, true] s))) =
    rep n [false, false, true, false, false, true] (cons false (cons false (cons true s))) :=
  rep_rotate n [false, false, true] [false, false, true, false, false, true] [false, false, true, false, false, true] rfl s

theorem r0 (n : Nat) (s : Tape) : cons false (rep n [false, true, false, false, true, false] s) =
    rep n [false, false, true, false, false, true] (cons false s) :=
  rep_rotate n [false] [false, true, false, false, true, false] [false, false, true, false, false, true] rfl s

theorem r00100 (n : Nat) (s : Tape) :
    cons false (cons false (cons true (cons false (cons false (rep n [true, false, false, true, false, false] s))))) =
    rep n [false, false, true, false, false, true] (cons false (cons false (cons true (cons false (cons false s))))) :=
  rep_rotate n [false, false, true, false, false] [true, false, false, true, false, false] [false, false, true, false, false, true] rfl s

/-- `00100` moved past an entry: the entries written by the leftward sweep are the entries `fE` again. -/
theorem app00100_hE (q : Nat) (X : Tape) :
    app [false, false, true, false, false] (hE q X) = fE q (app [false, false, true, false, false] X) := by
  show cons false (cons false (cons true (cons false (cons false (rep q [true, false, false, true, false, false] _))))) = _
  rw [r00100, fE, ← rep_app_comm]; rfl

theorem app00100_sq (ts : List Nat) (X : Tape) :
    app [false, false, true, false, false] (sq hE ts X) = sq fE ts (app [false, false, true, false, false] X) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [sq_cons, app00100_hE, ih]; rfl

theorem app00100_Rt (r : Nat) (C : Tape) :
    app [false, false, true, false, false] (Rt r C) =
      rep (r + 1) [false, false, true, false, false, true] (cons false (cons true (cons false (cons false (cons true C))))) := by
  show cons false (cons false (cons true (cons false (cons false (rep r [true, false, false, true, false, false] _))))) = _
  rw [r00100, ← rep_app_comm]; rfl

/-- The left of the start of the other kind of round trip, `L 1 1 0 (011011)^x 0 1 1 0 1`, nearest cell first. -/
def Lfa (x : Nat) (L : Tape) : Tape := app [true, false, true, true, false] (rep x [true, true, false, true, true, false] (app [false, true, true] L))

/-- The left of a round trip of the first kind: `L1 110110 1110 110 (110110)^x`, the last complemented entry
`1110 (110)^(2x+1)` (followed by `11`) and the end of the entry before it. -/
def Lx (x : Nat) (L1 : Tape) : Tape :=
  rep x [false, true, true, false, true, true] (app [false, true, true, false, true, true, true, false, true, true, false, true, true] L1)

/-- **One conveyor step**: from the boundary shape with the last complemented entry `1110 (110)^(2x+1) 11` on the
left and an odd counter `(001)^(2n+5)`, a round trip of each kind (and the turn between them) carry that entry
across: it becomes the odd front entry `a^(2x+3)`, the old front `a^(2y+1)` becomes the entry `a^(2y+2)`, the
entry before it on the left loses one `110` into the new `11`, and the counter loses two `001`. The result is the
same shape again. -/
theorem conveyor_step_pos (x y q r n : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, 0 < k ∧ steps k (tripStart y q r ts (Lx x L1) (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) =
      some (tripStart (x + 1) y r (q :: ts) (cons false (cons true (cons true L1)))
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
  -- the first kind
  obtain ⟨k1, h1⟩ := round_trip_odd y q r (n + 1) ts (Lx x L1)
  -- the turn near the boundary
  have h2 := turn_t x y L1 (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))))
  -- the start of the second kind
  have h3 := a_start x y (cons false (cons true (cons true L1)))
    (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
      (rep (n + 2) [false, false, true, false, false, true] blank))))))
  obtain ⟨k4, h4⟩ := pass_even (Lfa x (cons false (cons true (cons true L1)))) y r (n + 1) (q :: ts)
  have h5 := a_arrive x (cons false (cons true (cons true L1)))
    (sq hE (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank)))
  -- glue: the end of each piece is the start of the next, up to re-bracketing
  have e2 : steps (18 * x + 6 * y + 34) ⟨app [true, false, true] (front y (Lx x L1)),
      UB (sq hE (q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))))), .D⟩ =
      some ⟨cons true (cons true (cons false (cons true (cons true L1)))), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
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
  have e3 : steps (6 * x + 18 * y + 30) ⟨cons true (cons true (cons false (cons true (cons true L1)))), cons false (cons true (rep (x + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons true (rep (y + 1) [false, false, true, false, false, true] (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank))))))))))))))))), .B⟩ =
      some ⟨gE y (Lfa x (cons false (cons true (cons true L1)))), UR (sq fE (q :: ts) (rep (r + 1) [false, false, true, false, false, true] (cons false (cons true
          (rep (n + 2) [false, false, true, false, false, true] blank))))), .D⟩ := h3
  have e5 : steps (6 * x + 9) ⟨app [true, false, true] (Lfa x (cons false (cons true (cons true L1)))),
      UB (sq hE (y :: q :: ts) (Rt r (rep (n + 1) [false, false, true, false, false, true] blank))), .D⟩ =
      some (tripStart (x + 1) y r (q :: ts) (cons false (cons true (cons true L1)))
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

/-- The conveyor step without the remark that it takes at least one step. -/
theorem conveyor_step (x y q r n : Nat) (ts : List Nat) (L1 : Tape) :
    ∃ k, steps k (tripStart y q r ts (Lx x L1) (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) =
      some (tripStart (x + 1) y r (q :: ts) (cons false (cons true (cons true L1)))
        (rep (n + 1) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))) := by
  obtain ⟨k, _, h⟩ := conveyor_step_pos x y q r n ts L1
  exact ⟨k, h⟩

end H29687

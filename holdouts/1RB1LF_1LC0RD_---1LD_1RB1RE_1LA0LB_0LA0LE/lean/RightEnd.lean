import OneNumber
import EndRules

/-!
# The right end: how the big block sends the head back, and one number with the block

`OneNumber.lean` says what happens each time the head comes into the row from the right.  Here is the other half: the head
leaves the row as `1 B>` or `101 E>`, runs over what is at the right end, and comes back as `A> 1010`.  The right end is
one of five forms (`End`), and `back` is a table: from each form and each way of leaving, the form afterwards.  The big block
only switches between two forms of the same length, `1^(6m+11) 011` and `1^(6m+14)`; a long last gap loses one `10` a trip.

`number_with_end` puts both halves together: whole configurations of the machine, blank tape on both sides, before and after
one number of the row is rewritten.  `number_with_block`: the block has the same length afterwards.

Not in the table (`back` is `none`): the second form of the block, or a gap after one entry in state E, entered in state E.  There the
head goes back into the row in another way and the block and the last gap change their roles: a new round starts.
-/

namespace H34042

open TM

/-- How the head leaves the row. -/
inductive Exit where
  | B | E
  deriving DecidableEq, Repr

/-- One turn in the row, with the way it ends. -/
def TurnBy : Exit → Tape → Tape → Prop
  | .B => TurnB
  | .E => TurnE

/-- What is to the right of the row when the head comes in (behind the `1010`). -/
inductive End where
  /-- `1^(6m+11) 0 1 1` -/
  | blockA (m : Nat)
  /-- `1^(6m+14)` -/
  | blockB (m : Nat)
  /-- `(10)^(y+1) 11` -/
  | gap (y : Nat)
  /-- `(10)^(y+1) 11 01010 1011` -/
  | gapH (y : Nat)
  /-- `(10)^(y+1) 111 01010 11` -/
  | gapK (y : Nat)
  deriving DecidableEq, Repr

/-- The tape of an end, blank beyond it. -/
def End.tape : End → Tape
  | .blockA m => rep (m + 1) [true, true, true, true, true, true] (app [true, true, true, true, true, false, true, true] blank)
  | .blockB m => rep (m + 2) [true, true, true, true, true, true] (app [true, true] blank)
  | .gap y => rep (y + 1) [true, false] (app [true, true] blank)
  | .gapH y => rep (y + 1) [true, false] (app [true, true, false, true, false, true, false, true, false, true, true] blank)
  | .gapK y => rep (y + 1) [true, false] (app [true, true, true, false, true, false, true, false, true, true] blank)

/-- The table of the right end. -/
def back : End → Exit → Option End
  | .blockA m, _ => some (.blockB m)
  | .blockB m, .B => some (.blockA m)
  | .gap (y + 1), .B => some (.gap y)
  | .gap (y + 3), .E => some (.gapH y)
  | .gapH (y + 1), .B => some (.gapK y)
  | .gapK (y + 1), .B => some (.gapH (y + 1))
  | _, _ => none

/-- The head has just left the row `S`. -/
def leaving (S R : Tape) : Exit → Config
  | .B => ⟨cons true S, R, .B⟩
  | .E => ⟨app [true, false, true] S, R, .E⟩

/-- The head comes into the row `S` from the right. -/
def coming (S : Tape) (q : End) : Config := ⟨S, app [true, false, true, false] q.tape, .A⟩

/-! ## The table is right -/

theorem two_ones (n : Nat) (S : Tape) : app [true, true] (rep n [true, true, true, true, true, true] S) =
    rep n [true, true, true, true, true, true] (app [true, true] S) :=
  rep_rotate n [true, true] [true, true, true, true, true, true] _ rfl S

theorem back_rep (y : Nat) (S : Tape) :
    app [true, false, true] (rep (y + 2) [false, true] S) =
      app [true, false, true, false] (rep (y + 1) [true, false] (cons true S)) := by
  rw [rot10]; rfl

theorem back_ok {q q' : End} {e : Exit} (h : back q e = some q') (S : Tape) :
    ∃ n, steps n (leaving S q.tape e) = some (coming S q') := by
  cases q with
  | blockA m =>
    have e2 : app [true, true] (rep m [true, true, true, true, true, true] (app (List.replicate 12 true) blank)) =
        (End.blockB m).tape := by
      rw [two_ones]
      show _ = rep (m + 2) _ _
      rw [rep_add]; rfl
    have e6 : app [true, true, true, true, true, true] (rep (m + 1) [true, true, true, true, true, true]
        (app [true, true] blank)) = (End.blockB m).tape := rfl
    cases e with
    | B =>
      cases h
      exact ⟨_, (blockA_B m S).trans (congrArg (fun T => some (⟨S, app [true, false, true, false] T, .A⟩ : Config)) e2)⟩
    | E =>
      cases h
      exact ⟨_, (blockA_E m S).trans (congrArg (fun T => some (⟨S, app [true, false, true, false] T, .A⟩ : Config)) e6)⟩
  | blockB m =>
    cases e with
    | B =>
      cases h
      have e2 : app [true, true] (rep (m + 1) [true, true, true, true, true, true]
          (app [true, true, true, false, true, true] blank)) = (End.blockA m).tape := by
        rw [two_ones]; rfl
      exact ⟨_, (blockB_B m S).trans (congrArg (fun T => some (⟨S, app [true, false, true, false] T, .A⟩ : Config)) e2)⟩
    | E => cases h
  | gap y =>
    cases e with
    | B =>
      cases y with
      | zero => cases h
      | succ y =>
        cases h
        exact ⟨_, (gapEnd_B y S).trans (congrArg (fun T => some (⟨S, T, .A⟩ : Config)) (back_rep y _))⟩
    | E =>
      match y, h with
      | y + 3, h =>
        cases h
        exact ⟨_, (gapEnd_E y S).trans (congrArg (fun T => some (⟨S, T, .A⟩ : Config)) (back_rep y _))⟩
  | gapH y =>
    cases e with
    | E => cases y <;> cases h
    | B =>
      cases y with
      | zero => cases h
      | succ y =>
        cases h
        exact ⟨_, (gapH_B y S).trans (congrArg (fun T => some (⟨S, T, .A⟩ : Config)) (back_rep y _))⟩
  | gapK y =>
    cases e with
    | E => cases y <;> cases h
    | B =>
      cases y with
      | zero => cases h
      | succ y =>
        cases h
        refine ⟨_, (gapK_B y S).trans (congrArg (fun T => some (⟨S, T, .A⟩ : Config)) ((back_rep y _).trans ?_))⟩
        exact congrArg (app [true, false, true, false])
          (comm (y + 1) [true, false] (app [true, true, false, true, false, true, false, true, false, true, true] blank))

/-! ## Row and right end together -/

/-- Turns one after the other, with the way each of them ends. -/
inductive TurnsBy : List Exit → Tape → Tape → Prop
  | nil (S : Tape) : TurnsBy [] S S
  | cons {e : Exit} {es : List Exit} {S S' S'' : Tape} : TurnBy e S S' → TurnsBy es S' S'' → TurnsBy (e :: es) S S''

/-- The right end after a list of entries. -/
def backs : End → List Exit → Option End
  | q, [] => some q
  | q, e :: es => (back q e).bind (backs · es)

theorem one_trip {S S' : Tape} {q q' : End} {e : Exit} (h : TurnBy e S S') (hq : back q e = some q') :
    ∃ n, steps n (coming S q) = some (coming S' q') := by
  obtain ⟨b, hb⟩ := back_ok hq S'
  cases e with
  | B => obtain ⟨a, ha⟩ := h q.tape; exact ⟨a + b, steps_seq trans ha hb⟩
  | E => obtain ⟨a, ha⟩ := h q.tape; exact ⟨a + b, steps_seq trans ha hb⟩

/-- If the table goes through, so does the machine. -/
theorem trips {es : List Exit} {S S' : Tape} (h : TurnsBy es S S') :
    ∀ {q q' : End}, backs q es = some q' → ∃ n, steps n (coming S q) = some (coming S' q') := by
  induction h with
  | nil => intro q q' hq; cases hq; exact ⟨0, rfl⟩
  | @cons e es S S₁ S₂ t _ ih =>
    intro q q' hq
    cases hb : back q e with
    | none => simp [backs, hb] at hq
    | some r =>
      obtain ⟨a, ha⟩ := one_trip t hb
      obtain ⟨b, hb'⟩ := ih (by simpa [backs, hb] using hq)
      exact ⟨a + b, steps_seq trans ha hb'⟩

/-- The mark uses up a run and goes on: all these turns end in state B. -/
theorem mark_by (z : List (Nat × Nat)) (k₀ g : Nat) (w : List (Nat × Nat)) : ∀ x y : Nat,
    TurnsBy (List.replicate (x + 1) .B)
      (row z (gap y (mark (run x (gap (g + 3) (row w (gap (k₀ + 1) blank)))))))
      (row z (gap (y + 3 * x + 4) (single (gap g (row w (gap (k₀ + 3) blank))))))
  | 0, y => .cons ((turn_hop (turn_left_end w k₀) g y).row z) (.nil _)
  | x + 1, y => by
    have h := mark_by z k₀ g w x (y + 3)
    rw [show y + 3 + 3 * x + 4 = y + 3 * (x + 1) + 4 by omega] at h
    exact .cons (TurnB.row (turn_mark y (run x _)) z) h

/-- How the turn that makes the new mark ends: B behind a gap that is 1 mod 3, E behind one that is 2 mod 3. -/
def newExit (h : Nat) : Exit := if h % 3 = 1 then .B else .E

/-- The row before one number is rewritten: `W (10)^(g+3) (100)^(2b+2) (10)^h 100 (10)^(k+1) Z`. -/
def before (w z : List (Nat × Nat)) (k₀ g b h k : Nat) : Tape :=
  row z (gap (k + 1) (single (gap h (run (2 * b + 2) (gap (g + 3) (row w (gap (k₀ + 1) blank)))))))

/-- The row afterwards: `W' (10)^g 100 (10)^(6b+7) (100)^(2t+2) (10)^(k+2) Z`, with t = h / 3. -/
def after (w z : List (Nat × Nat)) (k₀ g b h k : Nat) : Tape :=
  row z (gap (k + 2) (run (2 * (h / 3) + 2) (gap (6 * b + 7) (single (gap g (row w (gap (k₀ + 3) blank)))))))

/-- `one_number` with the way each turn ends. -/
theorem one_number_by (w z : List (Nat × Nat)) (k₀ g b h k : Nat) (hh : h % 3 ≠ 0) :
    TurnsBy (newExit h :: List.replicate (2 * b + 2) .B) (before w z k₀ g b h k) (after w z k₀ g b h k) := by
  have rest := mark_by (z ++ [(h / 3 + 1, k + 2)]) k₀ g w (2 * b + 1) 0
  rw [row_append, row_append, show 0 + 3 * (2 * b + 1) + 4 = 6 * b + 7 by omega] at rest
  refine .cons ?_ rest
  let S := run (2 * b) (gap (g + 3) (row w (gap (k₀ + 1) blank)))
  rcases (by omega : h % 3 = 1 ∨ h % 3 = 2) with h1 | h2
  · have a := (turn_new_B k (h / 3) S).row z
    rw [show 3 * (h / 3) + 1 = h by omega] at a
    rw [show newExit h = .B from ite_eq_left h1]
    exact a
  · have a := (turn_new_E k (h / 3) S).row z
    rw [show 3 * (h / 3) + 2 = h by omega] at a
    rw [show newExit h = .E from ite_eq_right (by omega)]
    exact a

/-- **One number, on the whole tape.**  If the table of the right end goes through the 2b+3 trips, the machine rewrites one
number of the row and ends with the right end the table gives. -/
theorem number_with_end (w z : List (Nat × Nat)) (k₀ g b h k : Nat) (hh : h % 3 ≠ 0) {q q' : End}
    (hq : backs q (newExit h :: List.replicate (2 * b + 2) .B) = some q') :
    ∃ n, steps n (coming (before w z k₀ g b h k) q) = some (coming (after w z k₀ g b h k) q') :=
  trips (one_number_by w z k₀ g b h k hh) hq

theorem backs_block (m : Nat) : ∀ b : Nat, backs (.blockA m) (List.replicate (2 * b) .B) = some (.blockA m) ∧
    backs (.blockB m) (List.replicate (2 * b) .B) = some (.blockB m)
  | 0 => ⟨rfl, rfl⟩
  | b + 1 => backs_block m b

theorem backs_gap (y : Nat) : ∀ n : Nat, backs (.gap (y + n)) (List.replicate n .B) = some (.gap y)
  | 0 => rfl
  | n + 1 => backs_gap y n

/-- **The big block keeps its length** while a number of the row is rewritten: from its first form it goes to the second. -/
theorem number_with_block (w z : List (Nat × Nat)) (k₀ g b h k m : Nat) (hh : h % 3 ≠ 0) :
    ∃ n, steps n (coming (before w z k₀ g b h k) (.blockA m)) = some (coming (after w z k₀ g b h k) (.blockB m)) :=
  number_with_end w z k₀ g b h k hh ((backs_block m (b + 1)).2)

/-- From the second form back to the first, behind a gap that is 1 mod 3. -/
theorem number_with_block' (w z : List (Nat × Nat)) (k₀ g b h k m : Nat) (hh : h % 3 = 1) :
    ∃ n, steps n (coming (before w z k₀ g b h k) (.blockB m)) = some (coming (after w z k₀ g b h k) (.blockA m)) :=
  number_with_end w z k₀ g b h k (by omega)
    (by rw [show newExit h = .B from ite_eq_left hh]; exact (backs_block m (b + 1)).1)

/-- With a long last gap instead of the block, behind a gap that is 1 mod 3: it loses one `10` a trip. -/
theorem number_with_gap (w z : List (Nat × Nat)) (k₀ g b h k y : Nat) (hh : h % 3 = 1) :
    ∃ n, steps n (coming (before w z k₀ g b h k) (.gap (y + (2 * b + 3)))) =
      some (coming (after w z k₀ g b h k) (.gap y)) :=
  number_with_end w z k₀ g b h k (by omega)
    (by simpa [newExit, hh, List.replicate_succ] using backs_gap y (2 * b + 3))

end H34042

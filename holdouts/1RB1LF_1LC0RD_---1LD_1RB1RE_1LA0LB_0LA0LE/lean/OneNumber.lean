import NumberRules

/-!
# The rule for one number of the list

The tape left of the big block is a row of gaps `(10)^g`, runs `(100)^(2r)` and at most one single `100` (the mark of
the list form, written 2 there; a run `(100)^(2r)` is the number 6r+1 there, a gap `(10)^(g+1)` the number g).
Each time the head comes in from the right (`A> 1010`) it leaves again to the right, in state B or in state E, and the
row has changed in one place.  `one_number` says what 2b+3 such turns do, for all sizes and any row on both sides:

    W (10)^(g+3) (100)^(2b+2) (10)^h 100 (10)^(k+1) Z   ->   W' (10)^g 100 (10)^(6b+7) (100)^(2t+2) (10)^(k+2) Z

for h = 3t+1 and h = 3t+2.  W, the row from the blank left end on, keeps all its numbers but the first gap, which
grows by 2.  In list form this is `g [m] h [2] k -> g-3 [2] m-1 [M] k+1` of `py/step.py`.

On the way (`turn` by `turn`): the single `100` becomes a mark `110` left of the gap, which turns into a run; the mark takes the
old run `100` by `100` (2b+1 turns), each time adding 3 to the gap behind it; then the head passes the mark, turns round at the
left end, and on its way back leaves a single `100` in the place of the mark.

What this does not say: how the big block sends the head in again.
-/

namespace H34042

open TM

/-! ## The parts of the row; the left of the tape is written nearest cell first -/

/-- `S (10)^n` -/
def gap (n : Nat) (S : Tape) : Tape := rep n [false, true] S
/-- `S (100)^n` -/
def run (n : Nat) (S : Tape) : Tape := rep n [false, false, true] S
/-- `S 110` -/
def mark (S : Tape) : Tape := app [false, true, true] S
/-- `S 100` -/
def single (S : Tape) : Tape := app [false, false, true] S
/-- `S (100)^(2r) (10)^g ...`, the pair nearest the head first -/
def row : List (Nat × Nat) → Tape → Tape
  | [], S => S
  | (r, g) :: z, S => gap g (run (2 * r) (row z S))

/-- The head comes in at the right end of `S` as `A> 1010` and leaves as `S' 1 B>`, whatever is to the right. -/
def TurnB (S S' : Tape) : Prop := ∀ R, ∃ n,
  steps n ⟨S, app [true, false, true, false] R, .A⟩ = some ⟨cons true S', R, .B⟩
/-- The same with `S' 101 E>`. -/
def TurnE (S S' : Tape) : Prop := ∀ R, ∃ n,
  steps n ⟨S, app [true, false, true, false] R, .A⟩ = some ⟨app [true, false, true] S', R, .E⟩
/-- One turn, in either state. -/
def Turn (S S' : Tape) : Prop := TurnB S S' ∨ TurnE S S'

/-- `n` turns one after the other. -/
inductive Turns : Nat → Tape → Tape → Prop
  | zero (S : Tape) : Turns 0 S S
  | succ {n : Nat} {S S' S'' : Tape} : Turn S S' → Turns n S' S'' → Turns (n + 1) S S''

theorem Turns.trans {m n : Nat} {S S' S'' : Tape} (h : Turns m S S') (h' : Turns n S' S'') : Turns (m + n) S S'' := by
  induction h with
  | zero => simpa using h'
  | @succ m _ _ _ t _ ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e]
    exact .succ t (ih h')

/-! ## Re-bracketing -/

theorem rot10 (n : Nat) (S : Tape) : rep n [true, false] (cons true S) = cons true (rep n [false, true] S) :=
  (rep_rotate n [true] [false, true] [true, false] rfl S).symm

theorem rot01 (n : Nat) (S : Tape) : rep n [false, true] (cons false S) = cons false (rep n [true, false] S) :=
  (rep_rotate n [false] [true, false] [false, true] rfl S).symm

theorem comm (n : Nat) (w : List Bool) (S : Tape) : rep n w (app w S) = app w (rep n w S) :=
  (rep_app_comm n w S).trans (rep_succ n w S)

theorem run_two (n : Nat) (S : Tape) : rep n [false, false, true, false, false, true] S = run (2 * n) S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

theorem gap_three (n : Nat) (S : Tape) : rep n [false, true, false, true, false, true] S = gap (3 * n) S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-! ## Gaps and runs let the head through -/

theorem in_gap' (g : Nat) (S R : Tape) : ∃ n, steps n ⟨gap g S, app [true, false, true, false] R, .A⟩ =
    some ⟨S, app [true, false, true, false] (rep g [true, false] R), .A⟩ := by
  cases g with
  | zero => exact ⟨0, rfl⟩
  | succ g =>
    refine ⟨_, (in_gap g S R).trans ?_⟩
    rw [rot01, show cons true (cons false R) = app [true, false] R from rfl, comm]
    rfl

theorem in_run' (r : Nat) (S R : Tape) : ∃ n, steps n ⟨run (2 * r) S, app [true, false, true, false] R, .A⟩ =
    some ⟨S, app [true, false, true, false] (rep r [true, true, true, true, true, true] R), .A⟩ := by
  cases r with
  | zero => exact ⟨0, rfl⟩
  | succ r => exact ⟨_, by rw [← run_two]; exact in_run r S R⟩

theorem out_gap_B (g : Nat) (S R : Tape) : ∃ n, steps n ⟨cons true S, rep g [true, false] R, .B⟩ =
    some ⟨cons true (gap g S), R, .B⟩ := by
  cases g with
  | zero => exact ⟨0, rfl⟩
  | succ g => exact ⟨_, (outB_gap g (cons true S) R).trans (by rw [rot10]; rfl)⟩

theorem out_run_B (r : Nat) (S R : Tape) :
    ∃ n, steps n ⟨cons true S, rep r [true, true, true, true, true, true] R, .B⟩ =
    some ⟨cons true (run (2 * r) S), R, .B⟩ := by
  cases r with
  | zero => exact ⟨0, rfl⟩
  | succ r =>
    refine ⟨_, (outB_run r (cons true S) R).trans ?_⟩
    rw [← run_two, show cons true S = app [true] S from rfl,
      ← rep_rotate (r + 1) [true] [false, false, true, false, false, true] _ rfl S]
    rfl

theorem out_gap_E (g : Nat) (S R : Tape) : ∃ n, steps n ⟨app [true, false, true] S, rep g [true, false] R, .E⟩ =
    some ⟨app [true, false, true] (gap g S), R, .E⟩ := by
  cases g with
  | zero => exact ⟨0, rfl⟩
  | succ g =>
    refine ⟨_, (outE_gap g (app [false, true] S) R).trans ?_⟩
    rw [comm]; rfl

theorem out_run_E (r : Nat) (S R : Tape) :
    ∃ n, steps n ⟨app [true, false, true] S, rep r [true, true, true, true, true, true] R, .E⟩ =
    some ⟨app [true, false, true] (run (2 * r) S), R, .E⟩ := by
  cases r with
  | zero => exact ⟨0, rfl⟩
  | succ r =>
    refine ⟨_, (outE_run r (app [false, true] S) R).trans ?_⟩
    rw [← run_two, ← rep_rotate (r + 1) [false, true] [false, false, true, false, false, true] _ rfl S]
    rfl

theorem TurnB.gap {S S' : Tape} (h : TurnB S S') (g : Nat) : TurnB (gap g S) (gap g S') := fun R =>
  let ⟨_, a⟩ := in_gap' g S R
  let ⟨_, b⟩ := h (rep g [true, false] R)
  let ⟨_, c⟩ := out_gap_B g S' R
  ⟨_, steps_seq trans a (steps_seq trans b c)⟩

theorem TurnE.gap {S S' : Tape} (h : TurnE S S') (g : Nat) : TurnE (gap g S) (gap g S') := fun R =>
  let ⟨_, a⟩ := in_gap' g S R
  let ⟨_, b⟩ := h (rep g [true, false] R)
  let ⟨_, c⟩ := out_gap_E g S' R
  ⟨_, steps_seq trans a (steps_seq trans b c)⟩

theorem TurnB.run {S S' : Tape} (h : TurnB S S') (r : Nat) : TurnB (run (2 * r) S) (run (2 * r) S') := fun R =>
  let ⟨_, a⟩ := in_run' r S R
  let ⟨_, b⟩ := h (rep r [true, true, true, true, true, true] R)
  let ⟨_, c⟩ := out_run_B r S' R
  ⟨_, steps_seq trans a (steps_seq trans b c)⟩

theorem TurnE.run {S S' : Tape} (h : TurnE S S') (r : Nat) : TurnE (run (2 * r) S) (run (2 * r) S') := fun R =>
  let ⟨_, a⟩ := in_run' r S R
  let ⟨_, b⟩ := h (rep r [true, true, true, true, true, true] R)
  let ⟨_, c⟩ := out_run_E r S' R
  ⟨_, steps_seq trans a (steps_seq trans b c)⟩

theorem TurnB.row {S S' : Tape} (h : TurnB S S') : ∀ z, TurnB (row z S) (row z S')
  | [] => h
  | (r, g) :: z => ((TurnB.row h z).run r).gap g

theorem TurnE.row {S S' : Tape} (h : TurnE S S') : ∀ z, TurnE (row z S) (row z S')
  | [] => h
  | (r, g) :: z => ((TurnE.row h z).run r).gap g

/-- What a turn does does not depend on the gaps and runs between it and the right side. -/
theorem Turn.row {S S' : Tape} (h : Turn S S') (z : List (Nat × Nat)) : Turn (row z S) (row z S') :=
  h.elim (fun h => .inl (h.row z)) (fun h => .inr (h.row z))

theorem Turns.row {n : Nat} {S S' : Tape} (h : Turns n S S') (z : List (Nat × Nat)) :
    Turns n (row z S) (row z S') := by
  induction h with
  | zero => exact .zero _
  | succ t _ ih => exact .succ (t.row z) ih

/-! ## The left end and the mark -/

/-- A row with no mark: the head turns round at the left end, and only the first gap changes: it grows by 2. -/
theorem turn_left_end (z : List (Nat × Nat)) (k : Nat) :
    TurnE (row z (gap (k + 1) blank)) (row z (gap (k + 3) blank)) := by
  refine TurnE.row (fun R => ⟨_, (left_end k R).trans ?_⟩) z
  rw [show cons false (cons true blank) = app [false, true] blank from rfl, comm]
  rfl

/-- The mark takes one `100` from the run left of it; the gap behind it grows by 3. -/
theorem turn_mark (y : Nat) (S : Tape) : TurnB (gap y (mark (single S))) (gap (y + 3) (mark S)) := by
  refine fun R => ⟨_, (mark_eats y S R).trans ?_⟩
  rw [rot10, show cons false (cons true (cons false (cons true (cons true S)))) = app [false, true] (mark S) from rfl,
    comm]
  rfl

/-- With no run left of the mark, the head goes on to the left; if it comes back in state E, the mark becomes a single
`100`. -/
theorem turn_hop {S S' : Tape} (h : TurnE S S') (g y : Nat) :
    TurnB (gap y (mark (gap (g + 3) S))) (gap (y + 4) (single (gap g S'))) := by
  intro R
  let R' := rep g [true, false] (cons true (cons true (rep (y + 2) [false, true] (app [false, true, false] R))))
  have a : steps (2 * g + 2 * y + 9) ⟨gap y (mark (gap (g + 3) S)), app [true, false, true, false] R, .A⟩ =
      some ⟨S, app [true, false, true, false] R', .A⟩ := by
    refine (mark_in g y S R).trans ?_
    simp only [R', rot10]
    rfl
  obtain ⟨n, b⟩ := h R'
  have c : steps (8 * g + 2 * y + 11) ⟨app [true, false, true] S', R', .E⟩ =
      some ⟨cons true (gap (y + 4) (single (gap g S'))), R, .B⟩ := by
    refine (mark_out g y S' R).trans ?_
    rw [show cons false (cons true S') = app [false, true] S' from rfl, comm, rot10]
    rfl
  exact ⟨_, steps_seq trans a (steps_seq trans b c)⟩

/-- A single `100` behind a gap that is 1 mod 3: the gap becomes a run, with a mark left of it. -/
theorem turn_new_B (k t : Nat) (S : Tape) :
    TurnB (gap (k + 1) (single (gap (3 * t + 1) (single (single S)))))
      (gap (k + 2) (run (2 * t + 2) (mark (single S)))) := by
  intro R
  refine ⟨4 * k + 52 * t + 58, ?_⟩
  have h := mark_new_B k t S R
  rw [gap_three] at h
  have e : gap (k + 1) (single (gap (3 * t + 1) (single (single S)))) = rep k [false, true] (app [false, true]
      (single (gap (3 * t + 1) (single (single S))))) := (comm k _ _).symm
  rw [e]
  refine Eq.trans h ?_
  have f : rep t [false, true, false, false, true, false] (app [false, true] (mark (single S))) =
      app [false, true] (run (2 * t) (mark (single S))) := by
    rw [← run_two]; exact (rep_rotate t [false, true] [false, false, true, false, false, true] _ rfl _).symm
  have g : gap (k + 2) (run (2 * t + 2) (mark (single S))) = app [false, true] (rep k [false, true] (app [false, true]
      (run (2 * t + 2) (mark (single S))))) := by rw [comm]; rfl
  rw [g]
  have f' := congrArg (fun T => cons true (cons false (cons true (rep k [false, true] (cons false (cons true
    (cons false (cons false (cons true (cons false T)))))))))) f
  exact congrArg (fun T => some (⟨T, R, .B⟩ : Config)) f'

/-- The same behind a gap that is 2 mod 3; the head leaves in state E. -/
theorem turn_new_E (k t : Nat) (S : Tape) :
    TurnE (gap (k + 1) (single (gap (3 * t + 2) (single (single S)))))
      (gap (k + 2) (run (2 * t + 2) (mark (single S)))) := by
  intro R
  refine ⟨10 * k + 52 * t + 86, ?_⟩
  have h := mark_new_E k t S R
  rw [gap_three] at h
  have e : gap (k + 1) (single (gap (3 * t + 2) (single (single S)))) = rep k [false, true] (app [false, true]
      (single (gap (3 * t + 2) (single (single S))))) := (comm k _ _).symm
  rw [e]
  refine Eq.trans h ?_
  have f : rep t [true, false, false, true, false, false] (app [true] (single (mark (single S)))) =
      app [true] (single (run (2 * t) (mark (single S)))) := by
    rw [← run_two, ← rep_rotate t [true] [false, false, true, false, false, true] _ rfl]
    exact congrArg (app [true])
      (rep_rotate t [false, false, true] [false, false, true, false, false, true] _ rfl _).symm
  have g : gap (k + 2) (run (2 * t + 2) (mark (single S))) = app [false, true] (rep k [false, true] (app [false, true]
      (run (2 * t + 2) (mark (single S))))) := by rw [comm]; rfl
  rw [g]
  have f' := congrArg (fun T => app [true, false, true, false, true] (rep k [false, true] (cons false (cons true
    (cons false (cons false T)))))) f
  exact congrArg (fun T => some (⟨T, R, .E⟩ : Config)) f'

/-- The mark takes a whole run, one `100` a turn; behind it a gap and any row whose first part is a run. -/
theorem turns_mark (z : List (Nat × Nat)) (S : Tape) : ∀ x y : Nat,
    Turns x (row z (gap y (mark (run x S)))) (row z (gap (y + 3 * x) (mark S)))
  | 0, _ => .zero _
  | x + 1, y => by
    have h := turns_mark z S x (y + 3)
    rw [show y + 3 + 3 * x = y + 3 * (x + 1) by omega] at h
    exact .succ (Turn.row (.inl (turn_mark y (run x S))) z) h

theorem row_append (z : List (Nat × Nat)) (r g : Nat) (S : Tape) :
    row (z ++ [(r, g)]) S = row z (gap g (run (2 * r) S)) := by
  induction z with
  | nil => rfl
  | cons p z ih => exact congrArg (fun T => gap p.2 (run (2 * p.1) T)) ih

/-- **One visit to one number.**  Left to right, with `W` the row `w` behind the first gap and any row `z` on the right:

    W (10)^(g+3) (100)^(2b+2) (10)^h 100 (10)^(k+1) z  ->  W' (10)^g 100 (10)^(6b+7) (100)^(2t+2) (10)^(k+2) z

in 2b+3 turns, for h = 3t+1 and h = 3t+2.  The first 2b+2 turns use up the run `(100)^(2b+2)` and leave everything left of it
as it was (`W (10)^(g+3)`); the last one goes to the left end, where the first gap grows by 2. -/
theorem one_number (w z : List (Nat × Nat)) (k₀ g b h k t : Nat) (ht : h = 3 * t + 1 ∨ h = 3 * t + 2) :
    Turns (2 * b + 2)
      (row z (gap (k + 1) (single (gap h (run (2 * b + 2) (gap (g + 3) (row w (gap (k₀ + 1) blank))))))))
      (row z (gap (k + 2) (run (2 * t + 2) (gap (6 * b + 3) (mark (gap (g + 3) (row w (gap (k₀ + 1) blank)))))))) ∧
    TurnB
      (row z (gap (k + 2) (run (2 * t + 2) (gap (6 * b + 3) (mark (gap (g + 3) (row w (gap (k₀ + 1) blank))))))))
      (row z (gap (k + 2) (run (2 * t + 2) (gap (6 * b + 7) (single (gap g (row w (gap (k₀ + 3) blank)))))))) := by
  constructor
  · let S := run (2 * b) (gap (g + 3) (row w (gap (k₀ + 1) blank)))
    have first : Turn (gap (k + 1) (single (gap h (single (single S)))))
        (gap (k + 2) (run (2 * t + 2) (mark (single S)))) := by
      rcases ht with rfl | rfl
      · exact .inl (turn_new_B k t S)
      · exact .inr (turn_new_E k t S)
    have rest := turns_mark (z ++ [(t + 1, k + 2)]) (gap (g + 3) (row w (gap (k₀ + 1) blank))) (2 * b + 1) 0
    rw [row_append, row_append, show 0 + 3 * (2 * b + 1) = 6 * b + 3 by omega] at rest
    exact .succ (first.row z) rest
  · have last := (turn_hop (turn_left_end w k₀) g (6 * b + 3)).row (z ++ [(t + 1, k + 2)])
    rw [row_append, row_append] at last
    exact last

/-- The same in one line: 2b+3 turns. -/
theorem one_number_turns (w z : List (Nat × Nat)) (k₀ g b h k t : Nat) (ht : h = 3 * t + 1 ∨ h = 3 * t + 2) :
    Turns (2 * b + 3)
      (row z (gap (k + 1) (single (gap h (run (2 * b + 2) (gap (g + 3) (row w (gap (k₀ + 1) blank))))))))
      (row z (gap (k + 2) (run (2 * t + 2) (gap (6 * b + 7) (single (gap g (row w (gap (k₀ + 3) blank)))))))) :=
  let ⟨a, c⟩ := one_number w z k₀ g b h k t ht
  a.trans (.succ (.inl c) (.zero _))

end H34042

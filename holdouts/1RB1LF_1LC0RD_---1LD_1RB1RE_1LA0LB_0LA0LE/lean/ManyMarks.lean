import NewBlock
import ManyRules

/-!
# Rows with several marks

`OneNumber.lean` treats a mark whose left side `L` sends the head back in state E.  If there are more marks in `L`, the head
often comes back in state B.  Then it bounces off the mark and goes into `L` a second time, and what happens depends on how it comes back:

* `turn_merge`: in state B again: the mark is gone and the two gaps beside it are one gap;
* `turn_split0`, `turn_split1`, `turn_split2`: in state E, with a run at the end of `L`: the gap left of the mark becomes a run with
  a new mark left of it, like after a single `100`.  If the gap is 2 mod 3 (counted after the 4 copies the mark took) a second mark appears.

`turn_two_marks`: a single `100` behind a gap that is 0 mod 3, the case `one_number` leaves out: the new run comes with a second mark.

`block_H0`, `block_H2`, `block_K1`, `block_K2`: the four cases of the step from the last gap to the next block that `NewBlock.lean` leaves
out, up to the moment the head stands at the blank right end: the new block has a second mark.
-/

namespace H34042

open TM

/-! ## A normal form for tapes: single cells move out of a repeat towards the head -/

theorem nf01 (n : Nat) (S : Tape) :
    rep n [false, true] (cons false (cons true S)) = cons false (cons true (rep n [false, true] S)) := comm n [false, true] S

theorem nf001 (n : Nat) (S : Tape) : rep n [false, false, true] (cons false (cons false (cons true S))) =
    cons false (cons false (cons true (rep n [false, false, true] S))) := comm n [false, false, true] S

theorem nf6 (n : Nat) (S : Tape) :
    rep n [true, false, false, true, false, false] (cons true S) = cons true (rep (2 * n) [false, false, true] S) := by
  rw [show rep (2 * n) [false, false, true] S = _ from (run_two n S).symm]
  exact (rep_rotate n [true] [false, false, true, false, false, true] _ rfl S).symm

theorem nf6' (n : Nat) (S : Tape) : rep n [false, true, false, false, true, false] (cons false (cons true S)) =
    cons false (cons true (rep (2 * n) [false, false, true] S)) := by
  rw [show rep (2 * n) [false, false, true] S = _ from (run_two n S).symm]
  exact (rep_rotate n [false, true] [false, false, true, false, false, true] _ rfl S).symm

/-- Two tapes with the same normal form are equal. -/
macro "tape_eq" : tactic => `(tactic|
  simp only [gap, run, mark, single, leaving, app_cons, app_nil, rep_succ, rep_zero, Nat.mul_add, Nat.mul_one, rot10, nf01, nf001, nf6, nf6'])

/-! ## The mark between two gaps -/

/-- What is right of `L` when the head goes into it the second time. -/
def again (g y : Nat) (R : Tape) : Tape :=
  rep g [true, false] (app [true, true, true] (rep (y + 1) [false, true] (app [false, true, false] R)))

/-- The head comes back in state B, bounces off the mark and goes in again. -/
theorem bounce_back {L L₁ : Tape} (h : TurnB L L₁) (g y : Nat) (R : Tape) : ∃ n,
    steps n ⟨gap y (mark (gap (g + 4) L)), app [true, false, true, false] R, .A⟩ =
      some ⟨L₁, app [true, false, true, false] (again g y R), .A⟩ := by
  let R' := rep (g + 1) [true, false] (cons true (cons true (rep (y + 2) [false, true] (app [false, true, false] R))))
  have a : steps (2 * (g + 1) + 2 * y + 9) ⟨gap y (mark (gap (g + 4) L)), app [true, false, true, false] R, .A⟩ =
      some ⟨L, app [true, false, true, false] R', .A⟩ := by
    refine (mark_in (g + 1) y L R).trans ?_
    simp only [R', rot10]
    rfl
  obtain ⟨_, b⟩ := h R'
  refine ⟨_, steps_seq trans a (steps_seq trans b ((bounce g y L₁ R).trans ?_))⟩
  simp only [again, app_cons, app_nil, rot10]
  rfl

/-- The left side sends the head back in state B twice: the mark goes and the gaps join. -/
theorem turn_merge {L L₁ L₂ : Tape} (h₁ : TurnB L L₁) (h₂ : TurnB L₁ L₂) (g y : Nat) :
    TurnE (gap y (mark (gap (g + 4) L))) (gap (g + y + 3) L₂) := by
  intro R
  obtain ⟨_, a⟩ := bounce_back h₁ g y R
  obtain ⟨_, b⟩ := h₂ (again g y R)
  refine ⟨_, steps_seq trans a (steps_seq trans b ((merge g y L₂ R).trans ?_))⟩
  have e : cons false (rep g [true, false] (cons true L₂)) = gap (g + 1) L₂ := by rw [rot10]; rfl
  have f : gap (g + y + 3) L₂ = app [false, true] (gap (y + 1) (gap (g + 1) L₂)) := by
    unfold gap
    rw [← rep_add, show g + y + 3 = (y + 1 + (g + 1)) + 1 by omega]
    rfl
  rw [e, f]
  rfl

/-- State B, then state E with a run at the end of the row; the gap is 0 mod 3 after the mark took 4. -/
theorem turn_split0 {L L₁ S : Tape} (h₁ : TurnB L L₁) (h₂ : TurnE L₁ (single (single S))) (a y : Nat) :
    TurnB (gap (y + 2) (mark (gap (3 * a + 7) L)))
      (gap (y + 4) (run (2 * a + 4) (mark (single S)))) := by
  intro R
  obtain ⟨_, p⟩ := bounce_back h₁ (3 * a + 3) (y + 2) R
  obtain ⟨_, q⟩ := h₂ (again (3 * a + 3) (y + 2) R)
  have e : again (3 * a + 3) (y + 2) R = rep (a + 1) [true, false, true, false, true, false] (app [true, true, true]
      (rep (y + 3) [false, true] (app [false, true, false] R))) := by
    rw [three, again, show 3 * a + 3 = 3 * (a + 1) + 0 by omega, rep_add]; rfl
  rw [e] at q
  refine ⟨_, steps_seq trans p (steps_seq trans (by rw [e]; exact q) ((split0 a y S R).trans ?_))⟩
  tape_eq

/-- The same with a gap that is 1 mod 3. -/
theorem turn_split1 {L L₁ S : Tape} (h₁ : TurnB L L₁) (h₂ : TurnE L₁ (single (single S))) (a y : Nat) :
    TurnE (gap (y + 2) (mark (gap (3 * a + 8) L)))
      (gap (y + 4) (run (2 * a + 4) (mark (single S)))) := by
  intro R
  obtain ⟨_, p⟩ := bounce_back h₁ (3 * a + 4) (y + 2) R
  obtain ⟨_, q⟩ := h₂ (again (3 * a + 4) (y + 2) R)
  have e : again (3 * a + 4) (y + 2) R = rep (a + 1) [true, false, true, false, true, false] (app [true, false, true, true, true]
      (rep (y + 3) [false, true] (app [false, true, false] R))) := by
    rw [three, again, show 3 * a + 4 = 3 * (a + 1) + 1 by omega, rep_add]; rfl
  rw [e] at q
  refine ⟨_, steps_seq trans p (steps_seq trans (by rw [e]; exact q) ((split1 a y S R).trans ?_))⟩
  tape_eq

/-- The same with a gap that is 2 mod 3: there is a second mark in the new run. -/
theorem turn_split2 {L L₁ S : Tape} (h₁ : TurnB L L₁) (h₂ : TurnE L₁ (single (single S))) (a y : Nat) :
    TurnB (gap (y + 2) (mark (gap (3 * a + 9) L)))
      (gap (y + 3) (run 2 (mark (run (2 * a + 3) (mark (single S)))))) := by
  intro R
  obtain ⟨_, p⟩ := bounce_back h₁ (3 * a + 5) (y + 2) R
  obtain ⟨_, q⟩ := h₂ (again (3 * a + 5) (y + 2) R)
  have e : again (3 * a + 5) (y + 2) R = rep (a + 1) [true, false, true, false, true, false] (app [true, false, true, false, true, true, true]
      (rep (y + 3) [false, true] (app [false, true, false] R))) := by
    rw [three, again, show 3 * a + 5 = 3 * (a + 1) + 2 by omega, rep_add]; rfl
  rw [e] at q
  refine ⟨_, steps_seq trans p (steps_seq trans (by rw [e]; exact q) ((split2 a y S R).trans ?_))⟩
  tape_eq

/-! ## A gap that is 0 mod 3 -/

/-- A single `100` behind a gap that is 0 mod 3: the gap becomes a run between two marks. -/
theorem turn_two_marks (k t : Nat) (S : Tape) :
    TurnB (gap (k + 2) (single (gap (3 * t + 3) (single (single S)))))
      (gap (k + 2) (run 2 (mark (run (2 * t + 1) (mark (single S)))))) := by
  intro R
  have h := two_marks k t S R
  rw [gap_three, show 3 * (t + 1) = 3 * t + 3 by omega] at h
  refine ⟨_, h.trans ?_⟩
  tape_eq

/-! ## The last gap becomes the next block, with a second mark -/

/-- The head at the blank right end, behind the row `S`. -/
def atEnd (S : Tape) : Config := ⟨cons true S, blank, .E⟩

/-- `(10)^(3a+3) 11 01010 1011`. -/
theorem block_H0 (a : Nat) (S : Tape) : ∃ n,
    steps n (leaving (single (single (cons false S))) (End.gapH (3 * a + 2)).tape .E) =
      some (atEnd (gap 4 (run 2 (mark (run (2 * a + 1) (mark (single (cons false S)))))))) := by
  have e : (End.gapH (3 * a + 2)).tape = rep (a + 1) [true, false, true, false, true, false] (app [true, true, false, true, false, true, false, true, false, true, true] blank) := by
    rw [three]
    show rep (3 * a + 3) _ _ = _
    rw [show 3 * a + 3 = 3 * (a + 1) + 0 by omega, rep_add]; rfl
  rw [e]
  refine ⟨_, (blockH0 a S).trans ?_⟩
  simp only [atEnd]
  tape_eq

/-- `(10)^(3a+5) 11 01010 1011`. -/
theorem block_H2 (a : Nat) (S : Tape) : ∃ n,
    steps n (leaving (single (single (cons false S))) (End.gapH (3 * a + 4)).tape .E) =
      some (atEnd (gap 2 (mark (gap 4 (run (2 * a + 4) (mark (single (cons false S)))))))) := by
  have e : (End.gapH (3 * a + 4)).tape = rep (a + 1) [true, false, true, false, true, false] (app [true, false, true, false, true, true, false, true, false, true, false, true, false, true, true] blank) := by
    rw [three]
    show rep (3 * a + 5) _ _ = _
    rw [show 3 * a + 5 = 3 * (a + 1) + 2 by omega, rep_add]; rfl
  rw [e]
  refine ⟨_, (blockH2 a S).trans ?_⟩
  simp only [atEnd]
  tape_eq

/-- `(10)^(3a+4) 111 01010 11`. -/
theorem block_K1 (a : Nat) (S : Tape) : ∃ n,
    steps n (leaving (single (single (cons false S))) (End.gapK (3 * a + 3)).tape .E) =
      some (atEnd (gap 2 (mark (gap 2 (run (2 * a + 4) (mark (single (cons false S)))))))) := by
  have e : (End.gapK (3 * a + 3)).tape = rep (a + 1) [true, false, true, false, true, false] (app [true, false, true, true, true, false, true, false, true, false, true, true] blank) := by
    rw [three]
    show rep (3 * a + 4) _ _ = _
    rw [show 3 * a + 4 = 3 * (a + 1) + 1 by omega, rep_add]; rfl
  rw [e]
  refine ⟨_, (blockK1 a S).trans ?_⟩
  simp only [atEnd]
  tape_eq

/-- `(10)^(3a+5) 111 01010 11`. -/
theorem block_K2 (a : Nat) (S : Tape) : ∃ n,
    steps n (leaving (single (single (cons false S))) (End.gapK (3 * a + 4)).tape .E) =
      some (atEnd (gap 2 (run 2 (mark (run (2 * a + 3) (mark (single (cons false S)))))))) := by
  have e : (End.gapK (3 * a + 4)).tape = rep (a + 1) [true, false, true, false, true, false] (app [true, false, true, false, true, true, true, false, true, false, true, false, true, true] blank) := by
    rw [three]
    show rep (3 * a + 5) _ _ = _
    rw [show 3 * a + 5 = 3 * (a + 1) + 2 by omega, rep_add]; rfl
  rw [e]
  refine ⟨_, (blockK2 a S).trans ?_⟩
  simp only [atEnd]
  tape_eq

end H34042

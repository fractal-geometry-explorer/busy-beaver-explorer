import RoundEnd

/-!
# The other end of a round: the last gap becomes the next block

After one arrival in state E the last gap has one of the two forms `gapH`, `gapK` (`RightEnd.lean`).  The next arrival in state E ends
the round.  If the row ends in a run (`S 100 100`), two of the six cases (three remainders of the gap, two forms) give a new block at
once, proved here for all sizes and any `S`:

* `gapH_new_block`: `(10)^(3a+4) 11 01010 1011` becomes, after three more arrivals in state B, the block `1^(6a+14)`;
* `gapK_new_block`: `(10)^(3a+3) 111 01010 11` becomes, after one more arrival in state B, the block `1^(6a+14)`.

The row then ends in a new mark: `S 100 110`.  In the other four cases a second mark appears inside the new block; they are not treated here.
-/

namespace H34042

open TM

/-- A new block with `s` copies of `10` behind it: `1^(6m+6) (10)^s 11`. -/
def tail (m s : Nat) : Tape :=
  rep (m + 1) [true, true, true, true, true, true] (rep s [true, false] (app [true, true] blank))

/-- What the end of the round leaves at the blank end, read as a mark, a run and a gap. -/
theorem new_run (a : Nat) (T : Tape) :
    rep (a + 1) [false, true, false, false, true, false] (app [false, true] T) = app [false, true] (run (2 * a + 2) T) := by
  rw [show 2 * a + 2 = 2 * (a + 1) by omega, ← run_two]
  exact (rep_rotate (a + 1) [false, true] [false, false, true, false, false, true] _ rfl T).symm

theorem three (n : Nat) (T : Tape) : rep n [true, false, true, false, true, false] T = rep (3 * n) [true, false] T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-- A run and the last gap next to it, seen from the left of the run. -/
theorem coming_run (r y : Nat) (S : Tape) : ∃ n, steps n (coming (run (2 * (r + 1)) S) (.gap y)) =
    some ⟨S, app [true, false, true, false] (tail r (y + 1)), .A⟩ :=
  in_run' (r + 1) S (End.gap y).tape

theorem gapH_out (a : Nat) (S : Tape) : ∃ n, steps n (leaving (single (single S)) (End.gapH (3 * a + 3)).tape .E) =
    some ⟨mark (single S), app [true, false, true, false] (tail (a + 1) 3), .A⟩ := by
  have h : steps (76 * a + 170) (leaving (single (single S)) (End.gapH (3 * a + 3)).tape .E) =
      some ⟨cons true (gap (2 + 3) (run (2 * (a + 1 + 1)) (mark (single S)))), blank, .E⟩ := by
    have h := gapH_E a S
    rw [three, show 3 * (a + 1) = 3 * a + 3 by omega] at h
    refine Eq.trans (congrArg (steps _) ?_) (h.trans ?_)
    · show (⟨_, _, _⟩ : Config) = ⟨_, _, _⟩
      rw [show (End.gapH (3 * a + 3)).tape = rep (3 * a + 3 + 1) [true, false] _ from rfl, rep_add]
      rfl
    · have e := new_run a (mark (single S))
      exact congrArg (fun T => some (⟨T, blank, .E⟩ : Config))
        (congrArg (app [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false]) e)
  obtain ⟨_, t⟩ := tip_turn 2 (run (2 * (a + 1 + 1)) (mark (single S)))
  obtain ⟨_, c⟩ := coming_run (a + 1) 2 (mark (single S))
  exact ⟨_, steps_seq trans h (steps_seq trans t c)⟩

theorem gapK_out (a : Nat) (S : Tape) : ∃ n, steps n (leaving (single (single S)) (End.gapK (3 * a + 2)).tape .E) =
    some ⟨mark (single S), app [true, false, true, false] (tail (a + 1) 1), .A⟩ := by
  have h : steps (76 * a + 128) (leaving (single (single S)) (End.gapK (3 * a + 2)).tape .E) =
      some ⟨cons true (gap (0 + 3) (run (2 * (a + 1 + 1)) (mark (single S)))), blank, .E⟩ := by
    have h := gapK_E a S
    rw [three, show 3 * (a + 1) = 3 * a + 2 + 1 by omega] at h
    refine h.trans ?_
    have e := new_run a (mark (single S))
    exact congrArg (fun T => some (⟨T, blank, .E⟩ : Config))
      (congrArg (app [true, false, true, false, true, false, true, false, false, true, false]) e)
  obtain ⟨_, t⟩ := tip_turn 0 (run (2 * (a + 1 + 1)) (mark (single S)))
  obtain ⟨_, c⟩ := coming_run (a + 1) 0 (mark (single S))
  exact ⟨_, steps_seq trans h (steps_seq trans t c)⟩

/-- **The last gap `(10)^(3a+4) 11 01010 1011` becomes the block `1^(6a+14)`.** -/
theorem gapH_new_block (a : Nat) {S S₁ S₂ S₃ : Tape} (h₁ : TurnB (mark (single S)) S₁) (h₂ : TurnB S₁ S₂) (h₃ : TurnB S₂ S₃) :
    ∃ n, steps n (leaving (single (single S)) (End.gapH (3 * a + 3)).tape .E) = some (coming S₃ (.blockB a)) := by
  obtain ⟨_, o⟩ := gapH_out a S
  obtain ⟨_, t₁⟩ := h₁ (tail (a + 1) 3)
  obtain ⟨_, t₂⟩ := h₂ (tail (a + 1) 2)
  obtain ⟨_, t₃⟩ := h₃ (tail (a + 1) 1)
  exact ⟨_, steps_seq trans o (steps_seq trans t₁ (steps_seq trans (tail3_B (a + 1) S₁) (steps_seq trans t₂
    (steps_seq trans (tail2_B (a + 1) S₂) (steps_seq trans t₃ (tail1_B (a + 1) S₃))))))⟩

/-- **The last gap `(10)^(3a+3) 111 01010 11` becomes the block `1^(6a+14)`.** -/
theorem gapK_new_block (a : Nat) {S S₁ : Tape} (h₁ : TurnB (mark (single S)) S₁) :
    ∃ n, steps n (leaving (single (single S)) (End.gapK (3 * a + 2)).tape .E) = some (coming S₁ (.blockB a)) := by
  obtain ⟨_, o⟩ := gapK_out a S
  obtain ⟨_, t₁⟩ := h₁ (tail (a + 1) 1)
  exact ⟨_, steps_seq trans o (steps_seq trans t₁ (tail1_B (a + 1) S₁))⟩

/-- With a run `(100)^(x+5)` at the end of the row the three arrivals are there: the new mark takes three of its `100`. -/
theorem gapH_new_block_run (a x : Nat) (S : Tape) :
    ∃ n, steps n (leaving (run (x + 5) S) (End.gapH (3 * a + 3)).tape .E) =
      some (coming (gap 9 (mark (run (x + 1) S))) (.blockB a)) :=
  gapH_new_block a (turn_mark 0 (run (x + 3) S)) (turn_mark 3 (run (x + 2) S)) (turn_mark 6 (run (x + 1) S))

theorem gapK_new_block_run (a x : Nat) (S : Tape) :
    ∃ n, steps n (leaving (run (x + 2) S) (End.gapK (3 * a + 2)).tape .E) =
      some (coming (gap 3 (mark (run x S))) (.blockB a)) :=
  gapK_new_block a (turn_mark 0 (run x S))

end H34042

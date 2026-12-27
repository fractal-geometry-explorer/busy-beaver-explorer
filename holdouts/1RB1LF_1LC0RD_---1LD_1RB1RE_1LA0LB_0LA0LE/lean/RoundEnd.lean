import RightEnd

/-!
# The end of a round: the big block becomes the last gap

`RightEnd.lean` leaves out what happens when the head comes out of the row in state E and meets the second form of the block.
Then the block is used up in one go: its ones turn into `(100)^(2m+4)`, a mark at the blank end takes them one by one, and the
gap behind the mark grows by 2 each time.  The head then passes the mark, visits the row once more, and leaves a single `100`.

`round_end`: `V (10)^(g+3)` and the block `1^(6m+14)`   ->   `V'' (10)^g 100 (10)` and the last gap `(10)^(4m+10) 11`,

where V'' is V after two turns in state E.  `round_end_row` is the case where V is a row that begins at the blank left end:
its first gap grows by 4 and nothing else changes.
-/

namespace H34042

open TM

/-- The mark at the blank end uses up a run. -/
theorem eat_all (S : Tape) : ∀ x y : Nat, ∃ n,
    steps n ⟨cons true (gap y (mark (run x (cons false S)))), blank, .E⟩ =
      some ⟨cons true (gap (y + 2 * x) (mark (cons false S))), blank, .E⟩
  | 0, _ => ⟨0, rfl⟩
  | x + 1, y => by
    obtain ⟨n, hn⟩ := eat_all S x (y + 2)
    rw [show y + 2 + 2 * x = y + 2 * (x + 1) by omega] at hn
    -- the cell left of the `100` that is taken is a 0
    obtain ⟨S', hS⟩ : ∃ S', run x (cons false S) = cons false S' := by
      cases x with
      | zero => exact ⟨S, rfl⟩
      | succ x => exact ⟨_, rfl⟩
    have h : steps (4 * y + 13) ⟨cons true (gap y (mark (run (x + 1) (cons false S)))), blank, .E⟩ =
        some ⟨cons true (gap (y + 2) (mark (run x (cons false S)))), blank, .E⟩ := by
      rw [show run (x + 1) (cons false S) = single (run x (cons false S)) from rfl, hS]
      refine (tip_eats y S').trans ?_
      rw [rot10, show cons false (cons true (cons true (cons false S'))) = mark (cons false S') from rfl]
      rw [show gap (y + 2) (mark (cons false S')) = app [false, true] (gap y (app [false, true] (mark (cons false S')))) from
        by unfold gap; rw [comm]; rfl]
      rfl
    exact ⟨_, steps_seq trans h hn⟩

/-- The block of ones, entered in state E, becomes a mark at the blank end with a run left of it. -/
theorem block_to_mark (m : Nat) (S : Tape) : ∃ n, steps n (leaving S (End.blockB m).tape .E) =
    some ⟨cons true (mark (run (2 * m + 5) S)), blank, .E⟩ := by
  obtain ⟨n, hn⟩ := out_run_E (m + 2) S (app [true, true] blank)
  exact ⟨_, steps_seq trans hn (tip_mark (run (2 * (m + 2)) S))⟩

/-- At the blank end behind a gap the head turns round: the last three `10` and the end form the last gap. -/
theorem tip_turn (y : Nat) (S : Tape) : ∃ n, steps n ⟨cons true (gap (y + 3) S), blank, .E⟩ =
    some (coming S (.gap y)) := by
  refine ⟨_, (tip_back y S).trans ?_⟩
  rw [← rot10]
  rfl

/-- **The end of a round.**  `V` is what is left of the last gap, `V'` and `V''` what one and two turns in state E make of it. -/
theorem round_end {V V' V'' : Tape} (h₁ : TurnE V V') (h₂ : TurnE V' V'') (g m : Nat) :
    ∃ n, steps n (coming (gap (g + 3) V) (.blockB m)) =
      some (coming (gap 1 (single (gap g V''))) (.gap (4 * m + 9))) := by
  -- out of the row and through the block
  obtain ⟨_, a⟩ := (h₁.gap (g + 3)) (End.blockB m).tape
  obtain ⟨_, b⟩ := block_to_mark m (gap (g + 3) V')
  obtain ⟨_, c⟩ := eat_all (cons true (gap (g + 2) V')) (2 * m + 5) 0
  rw [show 0 + 2 * (2 * m + 5) = 4 * m + 10 by omega] at c
  -- past the mark, through the row, and back
  let R := rep g [true, false] (cons true (cons true (rep (4 * m + 9 + 3) [false, true] (cons true blank))))
  have d : steps (2 * g + 2 * (4 * m + 10) + 10) ⟨cons true (gap (4 * m + 10) (mark (gap (g + 3) V'))), blank, .E⟩ =
      some ⟨V', app [true, false, true, false] R, .A⟩ := by
    refine (tip_in g (4 * m + 10) V').trans ?_
    simp only [R, rot10]
    rfl
  obtain ⟨_, e⟩ := h₂ R
  have f : steps (8 * g + 2 * (4 * m + 9) + 11) ⟨app [true, false, true] V'', R, .E⟩ =
      some ⟨cons true (gap (4 * m + 9 + 3) (gap 1 (single (gap g V'')))), blank, .E⟩ := by
    refine (tip_out g (4 * m + 9) V'').trans ?_
    rw [show cons false (cons true V'') = app [false, true] V'' from rfl, comm, rot10,
      show gap (4 * m + 9 + 3) (gap 1 (single (gap g V''))) = app [false, true] (gap (4 * m + 9 + 3) (single (gap g V'')))
        from comm _ _ _]
    rfl
  obtain ⟨_, t⟩ := tip_turn (4 * m + 9) (gap 1 (single (gap g V'')))
  exact ⟨_, steps_seq trans a (steps_seq trans b (steps_seq trans c (steps_seq trans d (steps_seq trans e
    (steps_seq trans f t)))))⟩

/-- The end of a round for a row that begins at the blank left end: only its first gap changes, by 4. -/
theorem round_end_row (w : List (Nat × Nat)) (k₀ g m : Nat) :
    ∃ n, steps n (coming (gap (g + 3) (row w (gap (k₀ + 1) blank))) (.blockB m)) =
      some (coming (gap 1 (single (gap g (row w (gap (k₀ + 5) blank))))) (.gap (4 * m + 9))) :=
  round_end (turn_left_end w k₀) (turn_left_end w (k₀ + 2)) g m

end H34042

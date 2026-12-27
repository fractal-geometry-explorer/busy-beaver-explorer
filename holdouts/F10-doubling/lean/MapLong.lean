import MapPiece0
import MapPiece1
import MapPiece2
import MapPiece3

/-! # Neither machine of the F10 pair halts in its first 10^31 steps

The 30 pieces of the run of the common map (`MapPiece*.lean`, `native_decide`) put together. Written by `py/map_pieces.py`. -/

namespace F10

theorem all_pieces : ∀ i, i < 30 → piece 1000000 2500 saved i = true
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | 7, _ => piece7
  | 8, _ => piece8
  | 9, _ => piece9
  | 10, _ => piece10
  | 11, _ => piece11
  | 12, _ => piece12
  | 13, _ => piece13
  | 14, _ => piece14
  | 15, _ => piece15
  | 16, _ => piece16
  | 17, _ => piece17
  | 18, _ => piece18
  | 19, _ => piece19
  | 20, _ => piece20
  | 21, _ => piece21
  | 22, _ => piece22
  | 23, _ => piece23
  | 24, _ => piece24
  | 25, _ => piece25
  | 26, _ => piece26
  | 27, _ => piece27
  | 28, _ => piece28
  | 29, _ => piece29
  | _ + 30, h => absurd h (by omega)

theorem units_enough : 10 ^ 31 ≤ (saved.getLast (by simp [saved])).u * U := by unfold U; decide

/-- **`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` and `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` both run for more than 10^31 steps.** -/
theorem long_run : (∃ c, TM.steps H78424.trans (10 ^ 31) (TM.blankCfg .A) = some c) ∧
    (∃ c, TM.steps H25221.trans (10 ^ 31) (TM.blankCfg .A) = some c) := by
  obtain ⟨s, hs, hr⟩ := pieces 1000000 2500 saved s0 rfl 30 all_pieces
  refine run_ok 1000000 (2500 * 30) (10 ^ 31) ?_
  rw [hr]
  have e : s = saved.getLast (by simp [saved]) := (Option.some.inj hs).symm
  rw [e]
  exact units_enough

end F10

#print axioms F10.long_run

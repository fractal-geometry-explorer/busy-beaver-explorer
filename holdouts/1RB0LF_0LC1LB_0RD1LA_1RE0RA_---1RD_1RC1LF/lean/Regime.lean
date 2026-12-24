import Machine
import Rules
import Lap

/-!
# Regime 1 of 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF: two laps on the whole tape

Hand-written (thread "Write rule tables for four unproved machines").  Kernel only.

`AL k n` is the left part of the tape at an even left turn: blank, `10`, the fixed block `(1110)^(k+1)`, the
boundary `11110111`, a pristine stretch `(010111)^n` of the middle and a `0`.  Everything to its right is a window
of pairs (bit, 1) that ends the tape.  `regime1`: two laps later the left part is `AL k (n + 1)` and the window
bits `V` have become `inc (not (inc (not V)))`, read from the right end, provided neither carry leaves the window.
So in this regime the fixed block stays, the middle grows by one 6-cell block, and the right part is a counter.
-/

namespace H147101

open TM

/-- The left part at an even left turn (nearest cell first). -/
def AL (k n : Nat) : Tape :=
  cons false (rep n [true, true, true, false, true, false] (app [true, true, true, false, true, true, true, true]
    (rep (k + 1) [false, true, true, true] (app [false, true] blank))))

/-- The left part at an odd left turn. -/
def BL (k n : Nat) : Tape :=
  app [true, true, false, true] (rep n [true, true, true, true, false, true]
    (app [true, true, false, true, false, true, true, true, false]
    (rep (k + 1) [true, true, true, false] (app [true] blank))))

/-- What the odd left turn leaves: the even left part with one more block of the middle. -/
theorem bend_eq (k n : Nat) :
    app [false, true, true, true] (rep n [false, true, false, true, true, true]
      (app [false, true, false, true, true, true, false, true, true, true, true, false]
      (rep (k + 1) [true, true, true, false] (app [true] blank)))) = AL k (n + 1) := by
  show cons false (app [true, true, true] (rep n [false, true, false, true, true, true] _)) = _
  rw [rep_rotate n [true, true, true] [false, true, false, true, true, true]
    [true, true, true, false, true, false] rfl]
  show cons false (rep n [true, true, true, false, true, false] (app [true, true, true, false, true, false]
    (app [true, true, true, false, true, true, true, true]
    (app [false] (rep (k + 1) [true, true, true, false] (app [true] blank)))))) = _
  rw [rep_app_comm, rep_rotate (k + 1) [false] [true, true, true, false] [false, true, true, true] rfl]
  rfl

theorem turnA (k n : Nat) (R : Tape) : Rch ⟨AL k n, cons true R, .F⟩ ⟨BL k n, R, .D⟩ :=
  ⟨_, turnA1 k n R⟩

theorem turnB (k n : Nat) (R : Tape) : Rch ⟨BL k n, cons true R, .F⟩ ⟨AL k (n + 1), R, .D⟩ := by
  rw [← bend_eq]
  exact ⟨_, turnB1 k n R⟩

/-- **Regime 1, two laps.**  From an even left turn to the next one: the fixed block is unchanged, the middle is
one block longer, and the window bits have been complemented and incremented twice. -/
theorem regime1 (k n : Nat) (vs us ws : List Bool) (R : Tape)
    (h₁ : inc (vs.map (!·)).reverse = some us)
    (h₂ : inc (us.reverse.map (!·)).reverse = some ws) :
    Rch ⟨AL k n, cons true (encD vs (cons true (cons false (cons false (cons false R))))), .F⟩
      ⟨AL k (n + 1), cons true (encD ws.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans (turnA k n _) ?_
  refine Rch.trans (lap vs us h₁ _ _) ?_
  refine Rch.trans (turnB k n _) ?_
  exact lap us.reverse ws h₂ _ _

end H147101

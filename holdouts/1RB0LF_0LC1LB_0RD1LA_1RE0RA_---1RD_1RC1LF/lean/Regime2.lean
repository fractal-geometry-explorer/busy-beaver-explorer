import Machine
import Rules
import Lap

/-!
# Regime 2 of 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF: four laps on the whole tape

Assembled by hand from the four left-turn rules `turnR2a` ... `turnR2d` of `Rules.lean` (thread "Write rule tables
for four unproved machines").  Kernel only.

`PL j n` is the left part of the tape at the first of the four left turns: blank, `101110111`, the block
`(0111)^j`, the boundary `01101110`, a stretch `(101111101111)^n` of the middle and `1011`.  Everything to its
right is a window of pairs (bit, 1) that ends the tape.  `regime2`: four laps later the left part is
`PL (j + 6) n` with one copy less of the middle, and the window has gone through four laps of `Lap.lean`
(complement, then increment), provided no carry leaves the window.  So in this regime the block grows by six
copies of `0111` and the middle loses twelve cells every four laps, for all sizes.
-/

namespace H147101

open TM

/-- The left part at the first left turn of the four (nearest cell first). -/
def PL (j n : Nat) : Tape :=
  cons true (cons true (cons false (cons true (rep (n) [true, true, true, true, false, true, true, true, true,
    true, false, true] (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons
    false (rep (j) [true, true, true, false] (cons true (cons true (cons true (cons false (cons true (cons true
    (cons true (cons false (cons true (blank)))))))))))))))))))))))

/-- What the fourth left turn leaves is the first left part with a longer block. -/
theorem pl_end (j n : Nat) :
    cons true (cons true (cons false (cons true (rep (n) [true, true, true, true, false, true, true, true, true,
    true, false, true] (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons
    false (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons false (cons true
    (cons true (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons true (cons
    true (cons false (cons true (cons true (cons true (cons false (rep (j) [true, true, true, false] (cons true
    (cons true (cons true (cons false (cons true (cons true (cons true (cons false (cons true
    (blank)))))))))))))))))))))))))))))))))))))))))))))))
      = PL (j + 6) n := rfl

/-- **Regime 2, four laps.** -/
theorem regime2 (j n : Nat) (v₀ u₁ u₂ u₃ u₄ : List Bool) (R : Tape)
    (h₁ : inc (v₀.map (!·)).reverse = some u₁)
    (h₂ : inc (u₁.reverse.map (!·)).reverse = some u₂)
    (h₃ : inc (u₂.reverse.map (!·)).reverse = some u₃)
    (h₄ : inc (u₃.reverse.map (!·)).reverse = some u₄) :
    Rch ⟨PL j (n + 1), cons true (encD v₀ (cons true (cons false (cons false (cons false (cons false
          (cons false R))))))), .F⟩
      ⟨PL (j + 6) n, cons true (encD u₄.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans ⟨_, turnR2a j n _⟩ ?_
  refine Rch.trans (lap v₀ u₁ h₁ _ _) ?_
  refine Rch.trans ⟨_, turnR2b j n _⟩ ?_
  refine Rch.trans (lap u₁.reverse u₂ h₂ _ _) ?_
  refine Rch.trans ⟨_, turnR2c j n _⟩ ?_
  refine Rch.trans (lap u₂.reverse u₃ h₃ _ _) ?_
  refine Rch.trans ⟨_, turnR2d j n _⟩ ?_
  rw [pl_end]
  exact lap u₃.reverse u₄ h₄ _ _

end H147101

import Machine
import TM.Push

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the run as one map on one side of the tape

An instance of `tools/lean/TM/Push.lean`, which holds for all 13 two-word sweepers: put `10` in front of the word next to
the head and let the machine visit it once; that is one round of the run, for ever.  (This table has the rows in a mirror: `mir`, so the word is on the right of the head.)  In this table the
states C, A, B, E, D play the parts A, B, C, D, E there.  The run gets there after 13 steps, with the word `1`.
A visit starts in state E on the 0 next to the word and ends in state D.  Kernel only.
-/

namespace H122751.Push

open TM TM.Push

theorem rows : Rows (mir trans) .C .A .B .E .D := by constructor <;> rfl

/-- The word at the start. -/
def y₀ : Tape := app [true] blank

theorem start : TM.steps (mir trans) 13 (blankCfg .A) = some (cfg .C y₀) :=
  blank_reaches (mir trans) (c := ⟨false :: [true], [false, true], .C⟩) (by decide +kernel)

/-- `k` rounds lead to the word `y`. -/
abbrev Reached (k : Nat) (y : Tape) : Prop := Orbit (mir trans) .E .D y₀ k y

/-- **If the rounds go on for ever, this machine never halts from blank tape.** -/
theorem not_halts_of_rounds (H : ∀ k, ∃ y, Reached k y) : ¬ HaltsFromBlank := fun h =>
  not_halts_of_orbit rows start H (mir_of_halts h)

/-- **If a visit in a round halts, this machine halts from blank tape.** -/
theorem halts_of_round {k : Nat} {y : Tape} (o : Reached k y) (v : VisH (mir trans) .E (cons true (cons false y))) :
    HaltsFromBlank :=
  halts_of_mir (halts_of_orbit rows start o v)

end H122751.Push

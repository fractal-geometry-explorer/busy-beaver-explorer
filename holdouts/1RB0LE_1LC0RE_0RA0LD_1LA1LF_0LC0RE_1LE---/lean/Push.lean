import Machine
import TM.Push

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---: the run as one map on one side of the tape

An instance of `tools/lean/TM/Push.lean`, which holds for all 13 two-word sweepers: put `10` in front of the word next to
the head and let the machine visit it once; that is one round of the run, for ever.  In this table the
states A, B, C, D, E play the parts A, B, C, D, E there.  The run gets there after 8 steps, with the word `1`.
A visit starts in state D on the 0 next to the word and ends in state E.  Kernel only.
-/

namespace H64715.Push

open TM TM.Push

theorem rows : Rows trans .A .B .C .D .E := by constructor <;> rfl

/-- The word at the start. -/
def y₀ : Tape := app [true] blank

theorem start : TM.steps trans 8 (blankCfg .A) = some (cfg .A y₀) :=
  blank_reaches trans (c := ⟨false :: [true], [false, true], .A⟩) (by decide +kernel)

/-- `k` rounds lead to the word `y`. -/
abbrev Reached (k : Nat) (y : Tape) : Prop := Orbit trans .D .E y₀ k y

/-- **If the rounds go on for ever, this machine never halts from blank tape.** -/
theorem not_halts_of_rounds (H : ∀ k, ∃ y, Reached k y) : ¬ HaltsFromBlank := fun h =>
  not_halts_of_orbit rows start H h

/-- **If a visit in a round halts, this machine halts from blank tape.** -/
theorem halts_of_round {k : Nat} {y : Tape} (o : Reached k y) (v : VisH trans .D (cons true (cons false y))) :
    HaltsFromBlank :=
  halts_of_orbit rows start o v

end H64715.Push

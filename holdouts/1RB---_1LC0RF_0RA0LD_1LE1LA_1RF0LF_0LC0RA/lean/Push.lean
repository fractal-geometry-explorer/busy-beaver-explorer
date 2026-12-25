import Machine
import TM.Push

/-!
# 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA: the run as one map on one side of the tape

An instance of `tools/lean/TM/Push.lean`, which holds for all 13 two-word sweepers: put `10` in front of the word next to
the head and let the machine visit it once; that is one round of the run, for ever.  In this table the
states A, B, C, D, F play the parts A, B, C, D, E there.  The run gets there after 6 steps, with the word `1`.
A visit starts in state D on the 0 next to the word and ends in state F.  Kernel only.
-/

namespace H22247.Push

open TM TM.Push

theorem rows : Rows trans .A .B .C .D .F := by constructor <;> rfl

/-- The word at the start. -/
def y₀ : Tape := app [true] blank

theorem start : TM.steps trans 6 (blankCfg .A) = some (cfg .A y₀) :=
  blank_reaches trans (c := ⟨false :: [true], [false, true], .A⟩) (by decide +kernel)

/-- `k` rounds lead to the word `y`. -/
abbrev Reached (k : Nat) (y : Tape) : Prop := Orbit trans .D .F y₀ k y

/-- **If the rounds go on for ever, this machine never halts from blank tape.** -/
theorem not_halts_of_rounds (H : ∀ k, ∃ y, Reached k y) : ¬ HaltsFromBlank := fun h =>
  not_halts_of_orbit rows start H h

/-- **If a visit in a round halts, this machine halts from blank tape.** -/
theorem halts_of_round {k : Nat} {y : Tape} (o : Reached k y) (v : VisH trans .D (cons true (cons false y))) :
    HaltsFromBlank :=
  halts_of_orbit rows start o v

end H22247.Push

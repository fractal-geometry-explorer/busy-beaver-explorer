import Rules
import TM.ClockPhase

/-!
# The phase map of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE, and the halts-iff

`TM/ClockPhase.lean` turns the three local rules of a clock machine into the tick for every level, the stack of a
failed tick (the binary digits of the P-steps it did), and a phase map on tick starts `l F> 1^(3+2j) 0 w` whose
orbit decides halting.  Here: this machine's rules in that form (`spec`), and

    halts_iff : (∀ n, orb n ≠ fail) → (HaltsFromBlank ↔ ∃ n, orb n = halt)

A step of the orbit does all the ticks the P-orbit allows (blank tape on the left gives zeros for every tick),
jumps to the stack of the first tick that fails, runs from the failing P-step cell by cell to the next tick start
(the phase end: the stack is recoded and the block dissolved), and goes on.  The condition `fail` means that a
checked run (a P-step, or a phase end) did not end within 10^100 steps.  The Python model
`holdouts/R02-clock-word/py/cwmodel.py` computes the same orbit.
-/

namespace H131953

open TM

theorem zeros_cons' (n : Nat) (Y : Tape) : rep n [false] (cons false Y) = cons false (rep n [false] Y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-- The clock in the form of `TM/ClockPhase.lean`: `J(j) = 1^(3+2j) 0`, the P-step from `0 0 0 1 B> W`, the
sweep leaves `1 0` beyond the zeros. -/
def spec : CP.Spec St where
  δ := trans
  Y := .F
  Z := .B
  g := 2
  jc := CP.jstd [] 3 2
  PL := [true, false, false, false]
  PR := []
  C := [false, true]
  sweep := by
    intro j L W
    have h := rule_sweep j L W
    refine plus_of h ?_ ?_
    · simp only [CP.app_jstd, app_nil]
      show (⟨cons false (cons false L), _, _⟩ : Cfg St) = _
      rw [show 3 + 2 * j = 2 * j + 1 + 1 + 1 by omega, ← ones_snoc, ← ones_snoc]
      rfl
    · simp only [CP.app_zs, app_cons, app_nil]
      rw [zeros_cons']
  merge := by
    intro j L W
    have h := rule_merge L (rep (2 * j + 2) [true] (cons false W))
    refine star_of h ?_ ?_
    · simp only [CP.app_jstd, app_nil, app_cons]
      rw [show 3 + 2 * j = 2 * j + 2 + 1 by omega]
      rfl
    · simp only [CP.app_jstd, app_nil]
      rw [show 3 + 2 * (j + 1) = 2 * j + 2 + 1 + 1 + 1 by omega]
      rfl
  parse := CP.parseStd [] 3 2
  parse_ok := fun r j w h => CP.parseStd_ok [] 3 2 (by decide) r j w h
  FUEL := 10 ^ 100

/-- **Halts-iff**: the machine halts from blank tape if and only if the orbit of the phase map reaches `halt`. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, CP.orb spec .A n = .halt :=
  CP.halts_iff spec .A

end H131953

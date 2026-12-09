import Rules
import TM.ClockPhase

/-!
# The phase map of 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---, and the halts-iff

`TM/ClockPhase.lean` turns the three local rules of a clock machine into the tick for every level, the stack of a
failed tick (the binary digits of the P-steps it did), and a phase map on tick starts `l D> 0 1^(3+3j) 0 w` whose
orbit decides halting.  Here: this machine's rules in that form (`spec`), and

    halts_iff : (∀ n, orb n ≠ fail) → (HaltsFromBlank ↔ ∃ n, orb n = halt)

A step of the orbit does all the ticks that the zeros on the left and the P-orbit allow, then runs cell by cell to
the next tick start: from the stack of a failed tick (a phase end), or from the point where the zeros ran out (the
second clock of the README runs on the zeros a sweep left, and each of its rounds ends this way).  `fail` means that
a checked run (a P-step, or a plain run) did not end within 10^100 steps.  The Python model
`holdouts/R02-clock-word/py/cwmodel.py` computes the same orbit.
-/

namespace H74449

open TM

theorem zeros_cons' (n : Nat) (Y : Tape) : rep n [false] (cons false Y) = cons false (rep n [false] Y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-- The clock in the form of `TM/ClockPhase.lean`: `J(j) = 0 1^(3+3j) 0`, the P-step from `0 0 0 0 B> 0 W`, the
sweep leaves `0 1 0` beyond the zeros. -/
def spec : CP.Spec St where
  δ := trans
  Y := .D
  Z := .B
  g := 3
  jc := CP.jstd [false] 3 3
  PL := [false, false, false, false]
  PR := [false]
  C := [false, true, false]
  sweep := by
    intro j L W
    have h := rule_sweep j L W
    refine plus_of h ?_ ?_
    · simp only [CP.app_jstd, app_cons, app_nil]
      show (⟨cons false (cons false (cons false L)), _, _⟩ : Cfg St) = _
      rw [show 3 + 3 * j = 3 * j + 1 + 1 + 1 by omega, ← ones_snoc, ← ones_snoc, ← ones_snoc]
    · simp only [CP.app_zs, app_cons, app_nil]
      rw [zeros_cons']
  merge := by
    intro j L W
    have h := rule_merge L (rep (3 + 3 * j) [true] (cons false W))
    refine star_of h ?_ ?_
    · simp only [CP.app_jstd, app_nil, app_cons]
    · simp only [CP.app_jstd, app_nil, app_cons]
      rw [show 3 + 3 * (j + 1) = 3 + 3 * j + 1 + 1 + 1 by omega]
      rfl
  parse := CP.parseStd [false] 3 3
  parse_ok := fun r j w h => CP.parseStd_ok [false] 3 3 (by decide) r j w h
  FUEL := 10 ^ 100

/-- **Halts-iff**: the machine halts from blank tape if and only if the orbit of the phase map reaches `halt`. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, CP.orb spec .A n = .halt :=
  CP.halts_iff spec .A

end H74449

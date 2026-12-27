import Gaps

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: dangerous stored words come in families with period 3

Written by hand, on top of `Fork.lean` and `Gaps.lean`.

The head on its way out into the stored side takes the word `101010` (three gaps of 1) away in 18 steps, writes `010110` on
the other side, and is then in the same situation as before (`pass`).  So what lies below a long run of gaps of 1 only
matters through the length of the run modulo 3 (`passes`).

`family`: for every `n`, the stored word `11010010 (101010)^(n+1) 100010` with the head at `0110` leads to a source of
`Gaps.lean`, after `26 + 18 n` steps, whatever else is on the tape.  So there are arbitrarily long stored words that lead to a
source and that no list of words of bounded length can describe one by one.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382.Period

open TM Fork

set_option maxRecDepth 20000

/-- One word `101010` (nearest cell first here) is passed; `0110110` is found again. -/
theorem pass (X R : Tape) :
    steps 18 (view .C (app [false, true, false, true, false, true] X) (app [false, true, true, false, true, true, false] R)) =
      some (view .C X (app [false, true, true, false, true, true, false] (app [false, true, false, true, true, false] R))) := rfl

/-- **Period 3.**  Any number of these words is passed, and the head is in the same situation below them. -/
theorem passes (n : Nat) (X R : Tape) :
    steps (18 * n) (view .C (rep n [false, true, false, true, false, true] X) (app [false, true, true, false, true, true, false] R)) =
      some (view .C X (app [false, true, true, false, true, true, false] (rep n [false, true, false, true, true, false] R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := ih (app [false, true, false, true, true, false] R)
    rw [rep_app_comm] at h
    exact steps_congr trans (by omega) (steps_seq trans (pass (rep n [false, true, false, true, false, true] X) R) h)

/-- The way into the run, over `101010 100010`. -/
theorem enter (X R : Tape) :
    steps 26 (view .C (app [false, true, false, false, false, true, false, true, false, true, false, true] X) (app [false, true, true, false] R)) =
      some (view .C X (app [false, true, true, false, true, true, false] (app [false, false, true, false, true, false, false, true, false] R))) := rfl

/-- **An infinite family of dangerous stored words.**  `L` and `R` are arbitrary. -/
theorem family (n : Nat) (L R : Tape) :
    ∃ c, steps (26 + 18 * n) (view .C (app [false, true, false, false, false, true, false, true, false, true, false, true] (rep n [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, true] L)))
      (app [false, true, true, false] R)) = some c ∧ Gaps.Source c := by
  refine ⟨_, steps_seq trans (enter _ R) (passes n _ _), (.C, [false, true, false, false, true, false, true, true], [false, true, true, false, true]), by decide, L,
    app [true, false] (rep n [false, true, false, true, true, false] (app [false, false, true, false, true, false, false, true, false] R)), rfl⟩

end H112382.Period

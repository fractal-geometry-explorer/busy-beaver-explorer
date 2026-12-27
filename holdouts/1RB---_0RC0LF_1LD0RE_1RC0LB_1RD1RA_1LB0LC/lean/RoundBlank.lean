import RoundRun

/-! # No halt in the first 10^9 steps, for the three machines with this table

By compiled evaluation (`native_decide`) of the run of `RoundRun.lean`, about 45 s each. State A is this machine;
`1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` and `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` are the same table started
in state C (in a mirror) and in state D (`Siblings.lean`). -/

namespace H29687

open TM

theorem no_halt_A : ∃ c, steps (10 ^ 9) (blankCfg .A) = some c := reaches_spec (f := 10 ^ 9) (by native_decide)
theorem no_halt_C : ∃ c, steps (10 ^ 9) (blankCfg .C) = some c := reaches_spec (f := 10 ^ 9) (by native_decide)
theorem no_halt_D : ∃ c, steps (10 ^ 9) (blankCfg .D) = some c := reaches_spec (f := 10 ^ 9) (by native_decide)

end H29687

#print axioms H29687.no_halt_A

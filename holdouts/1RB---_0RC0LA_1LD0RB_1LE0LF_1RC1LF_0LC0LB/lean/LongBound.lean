import FastPass

/-!
# No halt in the first `10^2500` steps, from each of four starts

30,000 jumps from each start, by the map of `FastPass.lean`.  Not in `check.sh`: run `check_long.sh` (compiled code, about 8 minutes).
The starts C, D and E are the questions for the three other holdouts with this table (`halts_iff` in the `lean/Tie.lean` of their folders).
-/

namespace H49413

/-- **No halt in the first `10^2500` steps from blank tape.** -/
theorem long_run_A : ∃ c, steps (2 ^ 8305) init = some c := no_halt_of_jumps (n := 30000) at_A (by native_decide)

/-- The same started in state C: the run of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD. -/
theorem long_run_C : ∃ c, steps (2 ^ 8305) (TM.blankCfg .C : Config) = some c := no_halt_of_jumps (n := 30000) at_C (by native_decide)

/-- The same started in state D: the run of 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD. -/
theorem long_run_D : ∃ c, steps (2 ^ 8305) (TM.blankCfg .D : Config) = some c := no_halt_of_jumps (n := 30000) at_D (by native_decide)

/-- The same started in state E: the run of 1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---. -/
theorem long_run_E : ∃ c, steps (2 ^ 8305) (TM.blankCfg .E : Config) = some c := no_halt_of_jumps (n := 30000) at_E (by native_decide)

theorem ten : 10 ^ 2500 ≤ 2 ^ 8305 := by decide +kernel

end H49413

#print axioms H49413.long_run_A
#print axioms H49413.long_run_C
#print axioms H49413.long_run_D
#print axioms H49413.long_run_E

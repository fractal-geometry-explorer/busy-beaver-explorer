import FastCycle

/-!
# No halt in the first `10^1264` steps

10,000 overflow cycles from each start, by the jumps of `FastCycle.lean`.  Not in `check.sh`: run `check_long.sh` (compiled code, 3 minutes).
-/

namespace H99198

/-- **No halt in the first `10^1264` steps from blank tape.** -/
theorem long_run_A : ∃ c, steps (2 * 2 ^ 4200) init = some c := no_halt_A (n := 20001) (by native_decide)

/-- The same from blank tape in state B, which is the question for 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD (`Twin.lean` there). -/
theorem long_run_B : ∃ c, steps (2 * 2 ^ 4200) (TM.blankCfg .B : Config) = some c := no_halt_B (n := 20001) (by native_decide)

theorem ten : 10 ^ 1264 ≤ 2 * 2 ^ 4200 := by decide +kernel

end H99198

#print axioms H99198.long_run_A
#print axioms H99198.long_run_B

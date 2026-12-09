import Steady

/-!
# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA: from blank tape into the steady regime

After 47,003 steps from blank tape the run is at `X 21 M 3` with `M = [0, 0, 0, 2, 0, 0, 0]` (the tokens
`t_2^3 t_8 t_2^3`), checked by Lean's kernel on the list simulator.  With `steady_run` it then reaches `X 0 M 66`, where
the left end has eaten the whole block of `t_5` and meets `M`; so the machine halts from blank tape if and only if it
halts from `X 0 M 66` (`halts_iff_steady_exit`).
-/

set_option maxRecDepth 100000

namespace H124153

open TM

/-- The tape right of the head at step 47,003 (all visited cells). -/
def r47003 : List Bool :=
    [false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true,
    false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true,
    false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false,
    true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false,
    true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true,
    false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true,
    false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false,
    true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false,
    false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true,
    false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false,
    true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false,
    true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true,
    false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true,
    false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false,
    true, false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, true,
    false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false,
    true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true,
    false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true,
    false, true, false, false, true, false, true]

theorem start_steady : steps 47003 init = some (X 21 [0, 0, 0, 2, 0, 0, 0] 3) := by
  have e : fsteps 47003 (FCfg.blank .A) = some ⟨gl ++ [false], r47003, .A⟩ := by decide +kernel
  have h := blank_reaches trans e
  have e1 : app (gl ++ [false]) blank = app gl blank := app_zeros gl 1
  have e2 : app r47003 blank
      = app (tT ([0, 0, 0] ++ List.replicate 21 1 ++ [0, 0, 0, 2, 0, 0, 0] ++ List.replicate 3 1 ++ [0])) blank := by
    rw [← app_zeros r47003 1]; congr 1
  simp only [FCfg.toCfg, e1, e2] at h
  exact h

/-- The halting question from blank tape is the halting question from `X 0 M 66`: the first configuration at which
the steady regime ends (the left end meets the tokens `t_2^3 t_8 t_2^3`). -/
theorem halts_iff_steady_exit : HaltsFromBlank ↔ Halts trans (X 0 [0, 0, 0, 2, 0, 0, 0] 66) := by
  obtain ⟨n, hn⟩ := steady_run 21 [0, 0, 0, 2, 0, 0, 0] 3
  rw [HaltsFromBlank, halts_iff_of_steps' trans start_steady, halts_iff_of_steps' trans hn]

end H124153

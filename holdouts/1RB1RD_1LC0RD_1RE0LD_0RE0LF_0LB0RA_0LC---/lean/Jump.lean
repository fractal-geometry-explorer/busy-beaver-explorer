import Machine
import TM.Fin
import TM.Multiplier

/-!
# 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---: the jump over many visits, and what a halt needs

An instance of `tools/lean/TM/Multiplier.lean`.  State B reads the word on the right of the head, C visits the stack of
tokens on its left, D is the second reading mode after the word 1011.  The run from blank tape is there after 47 steps, with the stack `z` and the word `0101`.
-/

namespace H149024.Jump

open TM TM.Multiplier

/-- DeepMind's step rules, with their step counts. -/
theorem rules : Rules trans .B .C := by constructor <;> intros <;> rfl

theorem twin : Twin trans .B .D true := .alt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The state after 47 steps. -/
def s₀ : State := ⟨.rd, [.z], [false, true, false, true]⟩

theorem start : steps 47 init = some (s₀.cfg .B .C .D) :=
  blank_reaches trans (q := .A) (n := 47)
    (c := ⟨[true, false, false, false, true, false, true], [false, true, false, true], .B⟩) (by decide +kernel)

/-- If the program follows the run for `N` steps, the machine makes `N` steps from blank tape without a halt. -/
theorem runs {N : Nat} (g : Nat) (h : follow true 400 N g s₀ 47 = true) : ∃ c, steps N init = some c :=
  follow_sound rules twin g start h

/-- **No halt in the first 10^12 steps**, checked by Lean's kernel alone. -/
theorem runs_kernel : ∃ c, steps (10 ^ 12) init = some c := runs 20000 (by decide +kernel)

/-- **No halt in the first 10^50 steps**, by compiled evaluation (`native_decide`). -/
theorem runs_native : ∃ c, steps (10 ^ 50) init = some c := runs 1000000000 (by native_decide)

/-- **A halt needs a visit that empties the stack on a word that begins `0 1 1`**: if every visit made there comes back
out of the stack, the machine never halts. -/
theorem not_halts_of_visits
    (H : ∀ n s v, steps n init = some (rd .B (toks s) (app [false, true, true] v)) →
      ∃ s' c, Visit trans .B .C (toks s) (toks s') c) : ¬ HaltsFromBlank := by
  refine Multiplier.not_halts_of_visits rules twin start (fun n => ?_) H
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => exact fun h => nomatch h.1

end H149024.Jump

import KRules
import KArrive
import KPeriod
import Replay

/-!
# 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA does not halt: the kernel-only proof

`nonhalt_kernel` is `nonhalt` of `Replay.lean` with every `native_decide` replaced by the Lean kernel:

* the twelve cycle rules (`KRules.lean`, `T_ok_kernel`), the longest (201,007 moves) in 41 pieces;
* the arrival from blank tape (`KArrive.lean`, 5,037,044 moves in 1,008 pieces) and one period of the growth cycle
  (`KPeriod.lean`, 5,581,714 moves in 1,117 pieces), each piece of at most 5,000 moves checked by
  `decide +kernel`, the pieces glued by `run_trans` (`KChain.lean`).

Same executor, same soundness theorem `run_sound`, same runs; only the evaluator differs.  `KAxioms.lean` prints the
axioms: `propext`, `Classical.choice`, `Quot.sound`, and no `Lean.ofReduceBool`.  The check takes about 3 CPU-hours
(`check_kernel.sh`).
-/

namespace H65826

open TM

theorem reach_cyc_kernel : ∃ n x, steps n init = some (cyc (65 + 2 * x)) := by
  obtain ⟨n, hn⟩ := run_sound T_ok_kernel _ arrive_run_kernel (fun _ => 0)
  rw [den_cyc] at hn
  exact ⟨n, 8398822, hn⟩

theorem grow_cyc_kernel (x : Nat) :
    ∃ n, 0 < n ∧ steps n (cyc (65 + 2 * x)) = some (cyc (65 + 2 * (x + 160521464))) := by
  obtain ⟨n, hpos, hn⟩ := run_pos T_ok_kernel 5581713 rfl period_run_kernel (fun _ => x)
  rw [den_cyc, den_cyc] at hn
  have e1 : Cnt.eval (fun _ => x) ⟨65, [2]⟩ = 65 + 2 * x := by simp [Cnt.eval, dot]
  have e2 : Cnt.eval (fun _ => x) ⟨321042993, [2]⟩ = 65 + 2 * (x + 160521464) := by
    simp only [Cnt.eval, dot]; omega
  rw [e1, e2] at hn
  exact ⟨n, hpos, hn⟩

/-- **The machine does not halt from blank tape**, checked by the Lean kernel alone. -/
theorem nonhalt_kernel : ¬ HaltsFromBlank := nonhalting_of_growth_cycle reach_cyc_kernel grow_cyc_kernel

end H65826

import Run

/-!
# From blank tape to the first counter configuration

The run from blank tape reaches, after 4,713 steps, the configuration with items `d0 1 1, d0 11 5, d1 12 18` and
blocks `a = 8`, `b = 1` (`counter.first_K`).  Checked by Lean's kernel on the list simulator of `tools/lean/TM/Fin.lean`.
-/

namespace H83065

open TM

/-- The left tape after 4,713 steps, nearest cell first. -/
def startL : List Bool := [false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, false, false, true]

def its0 : List It := [.d false 1 1, .d false 11 5, .d true 12 18]

theorem start_fsteps : TM.fsteps trans 4713 (FCfg.blank .A) = some ⟨startL, [], .B⟩ := by decide +kernel

set_option maxRecDepth 100000 in
theorem start_left : app startL blank =
    rep 1 [false, true] (cons false (cons false (cons false (rep 8 [false, true] (enc its0 blank))))) := rfl

theorem start_reach : Reach init (Kc its0 8 1) := by
  have h := TM.blank_reaches trans start_fsteps
  refine ⟨4713, ?_⟩
  show TM.steps trans 4713 (blankCfg .A) = _
  rw [h]; simp only [FCfg.toCfg, Kc, start_left]; rfl

end H83065

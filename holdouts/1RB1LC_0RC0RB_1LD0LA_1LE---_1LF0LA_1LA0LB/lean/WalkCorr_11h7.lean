import WalkCorrKit

/-! Written by `py/gen_corr.py`; do not edit.  Correspondence lemmas of the steps 11h7 with the closed map. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower step_lt termO_lt termQ_lt)

local notation "rf" => List.replicate


theorem corr_11h7_oo : CorrStep f_11h7_oo := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_oo at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_e0 : CorrStep f_11h7_e0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_e0 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_e1 : CorrStep f_11h7_e1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_e1 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_o0 : CorrStep f_11h7_o0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_o0 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_o1 : CorrStep f_11h7_o1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_o1 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_00 : CorrStep f_11h7_00 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_00 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_10 : CorrStep f_11h7_10 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_10 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_001 : CorrStep f_11h7_001 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_001 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_0011 : CorrStep f_11h7_0011 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_0011 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_1011 : CorrStep f_11h7_1011 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_1011 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_0101 : CorrStep f_11h7_0101 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_0101 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_1101 : CorrStep f_11h7_1101 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_1101 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_00111 : CorrStep f_11h7_00111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_00111 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_010111 : CorrStep f_11h7_010111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_010111 at H; rw [if_neg (by decide)] at H; cases H)

theorem corr_11h7_110111 : CorrStep f_11h7_110111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_11h7_110111 at H; rw [if_neg (by decide)] at H; cases H)

end H49767

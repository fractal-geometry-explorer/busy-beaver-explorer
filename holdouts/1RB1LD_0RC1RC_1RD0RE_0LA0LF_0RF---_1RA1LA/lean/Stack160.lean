import Stack

/-!
# 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA: no halt in rounds that read at most 160 cells of the zone

The search of `Stack.lean` with the bound 160, evaluated by compiled code (`check_big.sh`).
-/

namespace H179721

open TM Rd

theorem ok_160 : allOk 160 = true := by native_decide

/-- If the machine halts from blank tape, a round has to start on a zone whose right end is one of the words `cuts 160`,
each longer than 160 cells. -/
theorem halts_beyond_160 (h : HaltsFromBlank) :
    ∃ t n ws s, steps t init = some (start n (app (cells ws) blank)) ∧ (n % 8, s) ∈ cuts 160 ∧ s <+: ws ∧
      160 < (cells s).length := by
  obtain ⟨t, n, ws, s, h1, _, _, h4, h5, h6⟩ := halts_cuts ok_160 h
  exact ⟨t, n, ws, s, h1, h4, h5, h6⟩

end H179721
#print axioms H179721.halts_beyond_160

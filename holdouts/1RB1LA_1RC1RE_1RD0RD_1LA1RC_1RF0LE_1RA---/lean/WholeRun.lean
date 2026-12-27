import Checkpoint
import FromBlank

/-!
# The whole chain of stocks, down to the left edge of the tape: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The checked simulator of Chain.lean and FromBlank.lean, run once from blank tape (native_decide, about 6 minutes compiled).
Each of the 79 stocks it meets is used up.  At the end nothing is left of the row of digits but one word u and 126 old cells.  There are
2,386,495 digits by then, so the machine has made more than 10^1436813 steps (`whole_run`).  `last_packet`: the next packet that passes the
row comes back in state E right of 1 0 1 1 1.  That is the start of a collapse (Collapse.lean).
-/

namespace H60438

open TM

set_option maxRecDepth 20000

/-- The last cells of the tape left of the row, nearest first. -/
def lastS : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, false]

/-- What the run ends with: digits in the row, digits passed in full, stocks met, tape left of the row. -/
def endOK (r : Run) : Bool := r.v == 2386495 && r.g == 2386495 && r.log.length == 79 && decide (r.T = [.u 1, .lit lastS])

theorem chain_ok : (chainR 699995313 460000).any (fun p => endOK p.2) = true := by native_decide

/-- **The end of the chain**: a checkpoint with a row of 2,386,495 digits right at the left edge. -/
theorem left_edge : ∃ s f, 4 ^ 2386495 ≤ s ∧ RowS 2386495 f ∧ steps s init = some (ckpt (f (rep 1 uL (app lastS blank)))) := by
  obtain ⟨p, h, h1⟩ : ∃ p, chainR 699995313 460000 = some p ∧ endOK p.2 = true := by
    have := chain_ok
    cases e : chainR 699995313 460000 with
    | none => rw [e] at this; cases this
    | some p => rw [e] at this; exact ⟨p, rfl, this⟩
  simp only [endOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hv, hg⟩, -⟩, hT⟩ := h1
  obtain ⟨s, f, h2, h3, h4⟩ := chain_steps h (by omega)
  rw [hv] at h3; rw [hg] at h2; rw [hT] at h4
  exact ⟨s, f, h2, h3, h4⟩

theorem ten_le3 : 10 ^ 1436813 ≤ 4 ^ 2386495 := by
  apply Nat.le_of_ble_eq_true
  decide +kernel

/-- **No halt in the first 10^1436813 steps from blank tape.** -/
theorem whole_run (n : Nat) (h : n ≤ 10 ^ 1436813) : ∃ c, steps n init = some c := by
  obtain ⟨s, f, h1, -, h2⟩ := left_edge
  exact all_steps ⟨s, _, h1, h2⟩ n (Nat.le_trans h ten_le3)

/-- The packet after that uses up the left end. -/
theorem last_ok : ((runG .E 0 [] lastS pk .E).bind (splitPre [true, true, true, false, true])).isSome = true := by decide +kernel

/-- **The packet that passes the row next comes out in state E, right of 1 0 1 1 1**: the collapse begins. -/
theorem last_packet : ∃ X, ∀ R, ∃ s, steps s ⟨app lastS blank, app pk R, .E⟩ = some ⟨app [true, true, true, false, true] X, R, .E⟩ := by
  obtain ⟨l, h⟩ := Option.isSome_iff_exists.mp last_ok
  obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨app l blank, fun R => ?_⟩
  obtain ⟨s, k⟩ := runG_sound .E 0 [] lastS pk .E l' h1 (Y := blank) (Y' := blank) rfl R
  rw [splitPre_sound _ _ _ h2, ← app_app] at k
  exact ⟨s, k⟩

end H60438

#print axioms H60438.left_edge
#print axioms H60438.whole_run
#print axioms H60438.last_packet

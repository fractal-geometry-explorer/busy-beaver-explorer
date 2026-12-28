import Machine
import TM.WaysRun

/-!
# The run in blocks of 8 cells, as a compiled definition

Written by `holdouts/ways_deep.py`; evaluated in `WaysLong.lean`.
-/

namespace H163738

open TM TM.Ways

def dec : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F
def enc : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The table of the machine on numbers. -/
def tab : Tab := fun q a => match trans (dec q) a with
  | none => none
  | some (w, .R, s) => some (w, true, enc s)
  | some (w, .L, s) => some (w, false, enc s)

theorem codes : Codes tab dec trans := by
  intro q a w d q' h
  have e : ∀ s, dec (enc s) = s := by intro s; cases s <;> rfl
  unfold tab at h
  split at h <;> cases h <;> simp_all

/-- The length to reach. -/
def waysN : Nat := 10 ^ 10000

def waysRun : Bool := reaches tab 8 waysN

end H163738

import Machine
import TM.Stream

/-!
# The machine for the stream program

The program of `tools/lean/TM/Stream.lean` cuts the tape into blocks and works out how the two sides of a cut answer each other. It takes the
table with the states written as numbers. `LongRun.lean` runs it with compiled code.
-/

namespace H125234

open TM

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The table of the machine, with numbers for the states. -/
def tab : Stream.Table
  | 0, false => some (true, .R, 1)
  | 0, true => some (false, .L, 3)
  | 1, false => some (true, .L, 2)
  | 1, true => some (true, .R, 4)
  | 2, false => some (true, .L, 5)
  | 2, true => some (false, .R, 0)
  | 3, false => some (true, .L, 0)
  | 3, true => some (true, .L, 3)
  | 4, false => some (true, .R, 2)
  | 4, true => some (false, .R, 4)
  | 5, true => some (true, .L, 2)
  | _, _ => none

theorem tab_num : ∀ q b, tab (num q) b = (trans q b).map (fun t => (t.1, t.2.1, num t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- `w`: cells in a block, `K`: how many crossings back a guess looks. -/
def reaches (w K T : Nat) : Bool := T ≤ (Stream.run tab w K T (10 ^ 9)).1.1

theorem runs_of_reaches {w K T : Nat} (h : reaches w K T = true) : ∃ c, steps T init = some c :=
  Stream.run_named (f := num) (q₀ := .A) rfl tab_num (of_decide_eq_true h)

end H125234

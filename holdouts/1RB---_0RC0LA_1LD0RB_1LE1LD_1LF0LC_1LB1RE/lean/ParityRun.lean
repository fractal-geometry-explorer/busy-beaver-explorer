import Machine
import TM.ParitySweep

/-!
# 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE: 10^13 steps without a halt

`tools/lean/TM/ParitySweep.lean` for this machine.  The slots are the 4-cell letters of the tape when the head is back at the
right end (`1 0 1 0` or `1 0 0 0`, read from that end, one cell off), the bits say which, and a round trip takes their running parities (`rule`).
The zone is the last few groups at the left end.  From step 16,839 on every round trip is made by the
big-number rule, about half as many of them at once as there are slots.
-/

namespace H24506

open TM TM.Parity

/-- Slots, carried words, states and step counts of this machine for `ParitySweep.lean`. -/
def dat : Dat St where
  blk s := bif s then [false, false, false, true] else [false, true, false, true]
  pre m := bif m then [true] else [true, true, true, true, false]
  mst m := bif m then .E else .F
  out m s := bif m then (bif s then [] else [true, true, true, false]) else (bif s then [true, true, true, false, true, true, true, true] else [true, true, true, true])
  X := [true, true]
  car m := bif m then [] else [false, true, false, true]
  R := .C
  a m s := bif m then (bif s then 4 else 4) else (bif s then 30 else 28)
  b m s := bif m then (bif s then 0 else 6) else (bif s then 14 else 8)
  c := 10
  e m := bif m then 0 else 6
  E := 6

theorem rule : Rule trans dat where
  left m s L Y := by cases m <;> cases s <;> exact ⟨_, Nat.le_refl _, rfl⟩
  right m s L Y := by cases m <;> cases s <;> exact ⟨_, Nat.le_refl _, rfl⟩
  turn L := ⟨6, by omega, rfl⟩
  cost m s := by cases m <;> cases s <;> decide
  top m := by cases m <;> decide

/-- The zone at step 16,839. -/
def z0 : List Bool := [true]

/-- The 40 slots at step 16,839 as a number, with the 1 of the fixed end below them. -/
def u0 : Nat := 868637405929

/-- The machine is at the start of a sweep then. -/
theorem start_ok : startOk trans dat .A 16839 u0 41 z0 = true := by native_decide

/-- A run of the big-number rule to `N` steps is a run of the machine. -/
theorem runs_of_go {N D : Nat} (h : go trans dat 100000 (build trans dat 100000 D z0 N u0 41) N 600 u0 41 0 z0 = true) :
    ∃ c, steps N init = some c :=
  no_halt rule start_ok h

/-- **10^13 steps from blank tape without a halt**, by compiled evaluation (`native_decide`). -/
theorem blank_runs_1e13 : ∃ c, steps (10 ^ 13) init = some c :=
  runs_of_go (D := 26) (by native_decide)

end H24506

import Machine
import TM.ClimbRun

/-!
# The run of ones as a number

`TM/ClimbRun.lean` for this table: `A` climbs the run of ones and adds one, `C` comes back down.  The run starts at
step 46,510, with `A` at the foot of 100 ones and the irregular word W (157 cells) on its left (`start_ok`, kernel).
From there W is kept as blocks of 12 cells and the run of ones as a number.  `ClimbLong.lean` runs it.
-/

namespace H81504

open TM TM.ClimbRun

def st : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def code : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

theorem st_code (q : St) : st (code q) = q := by cases q <;> rfl

theorem isClimb : Climb trans (st 0) .B (st 2) := ⟨rfl, rfl, rfl, rfl⟩

/-- W at step 46,510, in blocks of 12 cells, nearest first. -/
def W0 : List Nat := [1374, 3741, 3494, 3948, 3498, 3238, 3413, 1974, 3037, 978, 2981, 1780, 2910, 2048]

theorem start_ok : startOk trans 12 .A (st 0) 46510 100 W0 = true := by decide +kernel

/-- Does the run go on for `target` steps? -/
def goesOn (target : Nat) : Bool := run trans st code 12 6 0 2 46510 100 W0 target (10 ^ 15)

theorem runs {target : Nat} (h : goesOn target = true) : ∃ c, steps target init = some c :=
  runs_of_run st_code isClimb (by decide +kernel) start_ok h

end H81504

import Machine
import TM.ClimbRun

/-!
# The run of ones as a number

`TM/ClimbRun.lean` for the mirror image of this table (`mir`): `D` climbs the run of ones and adds one, `A` comes back.
The run starts at step 46,540, with `D` at the foot of 101 ones and the irregular word W (156 cells) next to it
(`start_ok`, kernel).  From there W is kept as blocks of 12 cells and the run of ones as a number.  `runs_mirror` carries
the bound back to the machine itself.  `ClimbLong.lean` runs it.
-/

namespace H92364

open TM TM.ClimbRun

/-- The table with left and right exchanged. -/
def mir (q : St) (b : Bool) : Option (Bool × Dir × St) := (trans q b).map fun t => (t.1, t.2.1.flip, t.2.2)

def st : Nat → St
  | 0 => .D | 1 => .E | 2 => .A | 3 => .B | 4 => .C | _ => .F

def code : St → Nat
  | .D => 0 | .E => 1 | .A => 2 | .B => 3 | .C => 4 | .F => 5

theorem st_code (q : St) : st (code q) = q := by cases q <;> rfl

theorem isClimb : Climb mir (st 0) .E (st 2) := ⟨rfl, rfl, rfl, rfl⟩

/-- W at step 46,540 (mirrored), in blocks of 12 cells, nearest first. -/
def W0 : List Nat := [1363, 1915, 2893, 3801, 2901, 2381, 2730, 3949, 1978, 1957, 1866, 3561, 1725]

theorem start_ok : startOk mir 12 .A (st 0) 46540 101 W0 = true := by decide +kernel

/-- Does the run go on for `target` steps? -/
def goesOn (target : Nat) : Bool := run mir st code 12 6 0 2 46540 101 W0 target (10 ^ 15)

theorem runs {target : Nat} (h : goesOn target = true) : ∃ c, steps target init = some c := by
  have h1 := runs_of_run st_code isClimb (by decide +kernel) start_ok h
  exact runs_mirror (δ := mir) (δ' := trans) id
    (fun q b => by cases q <;> cases b <;> rfl) (q := .A) h1

end H92364

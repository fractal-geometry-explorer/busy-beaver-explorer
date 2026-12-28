import SeaRun
import Zones

/-!
# 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD: a halt needs many copy bits in a row

`Zones.halt_needs_copies` for this machine: from step 31,006 (`SeaRun.start_ok`) the run is round trips of the defect sea.
The table of zones that come up with at most `R` copy bits in a row is built by a search (`Sea.build`), its moves are
checked by running the machine on the zone alone (`Tab.ok`), and the ages of its zones by `Sea.closed`.  With both checks
the machine can halt only after a round trip that brings the `(R+1)`-th copy bit in a row.  The checks for `R = 40`
are here; `ZoneLong.lean` has larger `R`.
-/

namespace H87199

open TM Sea

/-- The ages of the zones of a table: the fewest copy bits in a row with which each can come up from zone 0 (a search;
`Sea.closed` checks the result). -/
def ages (t : Tab) (R : Nat) : Array Nat := Id.run do
  let n := t.zs.size
  let mut age : Array Nat := (Array.replicate n (R + 1)).set! 0 0
  let mut changed := true
  while changed do
    changed := false
    for i in [0:n] do
      let a := age.getD i (R + 1)
      if a ≤ R then
        if let some (j, _, _) := t.get i true then
          if age.getD j (R + 1) > 0 then
            age := age.set! j 0; changed := true
        if a < R then
          if let some (j, _, _) := t.get i false then
            if age.getD j (R + 1) > a + 1 then
              age := age.set! j (a + 1); changed := true
  return age

/-- The zone table for `R`. -/
def tab (R : Nat) : Tab := build trans dat 50000 R z0

/-- The three checks, by compiled evaluation. -/
def checks (R : Nat) : Bool :=
  let t := tab R
  t.ok trans dat 50000 && closed t R (ages t R) && t.z 0 == z0

/-- **If the machine halts, then at some round trip from step 31,006 on, after `R` copy bits in a row, the next bit is a
copy bit too**, for every `R` whose table passes the checks.  The configuration is in the machine's run. -/
theorem halt_needs_copies_of {R : Nat} (hc : checks R = true) (hh : HaltsFromBlank) :
    ∃ k s, mrun (tab R) R ⟨0, u0, 42, 0⟩ k = some s ∧ s.r = R ∧ bit s.u s.n = false ∧
      ∃ N, steps N init = some (cf dat s.u s.n ((tab R).z s.i)) := by
  simp only [checks, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hok, hcl⟩, hz⟩ := hc
  have hst : TM.steps trans 31006 init = some (cf dat u0 42 ((tab R).z 0)) := by rw [hz]; exact start_ok
  have u00 : u0.testBit 0 = true := by decide
  exact halt_needs_copies rule hok hcl (by omega) u00 hst hh

/-- **A halt needs more than 40 copy bits in a row.** -/
theorem halt_needs_41_copies (hh : HaltsFromBlank) :
    ∃ k s, mrun (tab 40) 40 ⟨0, u0, 42, 0⟩ k = some s ∧ s.r = 40 ∧ bit s.u s.n = false ∧
      ∃ N, steps N init = some (cf dat s.u s.n ((tab 40).z s.i)) :=
  halt_needs_copies_of (by native_decide) hh

end H87199

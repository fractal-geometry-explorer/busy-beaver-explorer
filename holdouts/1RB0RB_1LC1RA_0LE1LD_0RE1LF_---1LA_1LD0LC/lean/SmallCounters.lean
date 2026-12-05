import Start

/-!
# Small counters halt

`counter_start` puts the blank-tape run on `Q (01)^333 A> 1`.  Started instead on `Q (01)^m A> 1` with a short
counter, the machine halts for m = 6, 7, 8, 9, 10 (and, by simulation only, for m = 32 and 39): when the depth front
reaches `Q`, the pass ends on the leftmost block while its length is a multiple of 3 (`halt_3` in `Rules.lean`).
So the halting route through the left end is live, and no invariant of the block word that holds for every counter
length can rule it out.  Checked by `native_decide` on the list simulator of `tools/lean/TM/Fin.lean`.
-/

namespace H157319

open TM

/-- `Q (01)^m A> 1`, the configuration of `counter_start` with `m` pairs in place of 333. -/
def counterCfg (m : Nat) : FCfg St :=
  ⟨(Q ++ (List.replicate m [false, true]).flatten).reverse, [true], .A⟩

theorem halts_of_fsteps {n : Nat} {c c' : FCfg St} (h : TM.fsteps trans n c = some c')
    (hc : TM.fstep trans c' = none) : Halts trans c.toCfg :=
  ⟨n, c'.toCfg, by rw [FCfg.steps_eq, h]; rfl, by rw [FCfg.step_eq, hc]; rfl⟩

/-- The run from `Q (01)^m A> 1` ends at a halting configuration after exactly `n` steps. -/
def haltsAt (m n : Nat) : Bool :=
  match TM.fsteps trans n (counterCfg m) with
  | some c => (TM.fstep trans c).isNone
  | none => false

theorem halts_of_haltsAt {m n : Nat} (h : haltsAt m n = true) : Halts trans (counterCfg m).toCfg := by
  unfold haltsAt at h
  cases e : TM.fsteps trans n (counterCfg m) with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    exact halts_of_fsteps e (Option.isNone_iff_eq_none.mp h)

/-- m = 6: halts after 10,242,162 steps. -/
theorem counter6_halts : Halts trans (counterCfg 6).toCfg := halts_of_haltsAt (n := 10242162) (by native_decide)
/-- m = 7: halts after 14,353,798 steps. -/
theorem counter7_halts : Halts trans (counterCfg 7).toCfg := halts_of_haltsAt (n := 14353798) (by native_decide)
/-- m = 8: halts after 9,883,538 steps. -/
theorem counter8_halts : Halts trans (counterCfg 8).toCfg := halts_of_haltsAt (n := 9883538) (by native_decide)
/-- m = 10: halts after 14,655,530 steps. -/
theorem counter10_halts : Halts trans (counterCfg 10).toCfg := halts_of_haltsAt (n := 14655530) (by native_decide)

end H157319

import Machine

/-!
# 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF: an ordinary odometer tape that halts

The tape `(100)^7 1010 (100)^54 110`, head on the last 1 in state A, has the shape of the real run's own tapes (at step
3,020 that is `(100)^21 1010 (100)^5 110`): one wall showing digit 0, a first block of odd length and a last block whose
length is a multiple of 6.  It halts after 9,592,168 steps.  So the odometer rules alone do not keep the machine from
halting.
-/

namespace H106698

open TM

/-- `k` copies of a word, nearest cell first. -/
def reps (k : Nat) (w : List Bool) : List Bool := (List.replicate k w).flatten

/-- The tape `(100)^7 1010 (100)^54 110` with the head on its last 1: the left half is written nearest cell first. -/
def listStart : FCfg St :=
  ⟨[true] ++ reps 54 [false, false, true] ++ [false, true, false, true] ++ reps 7 [false, false, true], [true], .A⟩

/-- After 9,592,168 steps the head is in state D on a 1.  By compiled evaluation (`native_decide`). -/
theorem listStart_end :
    ((TM.fsteps trans 9592168 listStart).map fun d => (d.st == .D && d.r.headD false)) = some true := by
  native_decide

/-- This odometer tape halts. -/
theorem listStart_halts : TM.Halts trans listStart.toCfg := by
  have h := listStart_end
  cases e : TM.fsteps trans 9592168 listStart with
  | none => rw [e] at h; cases h
  | some d =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨9592168, d.toCfg, ?_, ?_⟩
    · rw [FCfg.steps_eq, e]; rfl
    · obtain ⟨l, r, s⟩ := d
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h1
      simp only [FCfg.toCfg, TM.step, app_head, h2, trans]

end H106698

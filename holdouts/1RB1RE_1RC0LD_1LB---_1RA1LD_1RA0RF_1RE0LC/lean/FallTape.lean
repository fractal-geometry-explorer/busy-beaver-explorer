import LeftEnd

/-!
# A tape on which the block falls four words in a row and the machine halts

The first of the two growth facts asked for a bound on how far the block can fall that holds for every region.  Here
is a tape with a good left end (`Good`, the only thing known about every round end) and a block of 4 words from which
the machine halts.  So `Good` and a block of 4 words are not enough; the same region under a longer block loses 5 words
in 5 rounds (`region/falls.py check`).  The region was found by `region/fallsearch.cpp`.
-/

namespace H151599

open TM

namespace Round

/-- 187 pairs, nearest to the block first. -/
def fallRegion : List P :=
  [.o, .z, .o, .z, .z, .o, .z, .z, .z, .o, .o, .o, .z, .z, .z, .o, .z, .z, .z, .z, .z, .z, .z, .z, .z, .z, .z, .o,
   .o, .z, .z, .z, .z, .o, .z, .o, .z, .z, .o, .z, .o, .z, .o, .z, .z, .z, .o, .z, .z, .o, .z, .o, .z, .z, .o, .z,
   .z, .z, .o, .z, .z, .z, .z, .z, .o, .z, .z, .z, .o, .z, .o, .z, .z, .z, .z, .o, .o, .z, .z, .z, .z, .z, .o, .z,
   .z, .z, .z, .o, .z, .o, .z, .o, .z, .z, .z, .o, .z, .z, .z, .o, .z, .z, .z, .z, .z, .z, .o, .o, .z, .z, .z, .z,
   .o, .o, .z, .z, .z, .o, .z, .o, .z, .z, .z, .o, .z, .z, .z, .z, .o, .z, .z, .z, .z, .o, .z, .o, .z, .z, .z, .z,
   .z, .z, .o, .z, .o, .z, .o, .z, .o, .z, .z, .z, .o, .z, .o, .z, .z, .o, .z, .z, .z, .o, .z, .z, .z, .z, .z, .z,
   .o, .z, .z, .z, .o, .z, .o, .z, .z, .o, .z, .o, .z, .z, .z, .z, .o, .o, .o]

/-- Four copies of the block word `0011`. -/
def fourWords : List P := [.o, .o, .z, .z, .o, .o, .z, .z, .o, .o, .z, .z, .o, .o, .z, .z]

theorem good_fall : Good (fourWords ++ fallRegion) :=
  ⟨by have h : (fourWords ++ fallRegion).all P.bit = true := by decide +kernel
      exact List.all_eq_true.mp h,
   .o, (fourWords ++ fallRegion).tail.take 199, by decide +kernel⟩

def cells : List P → List Bool
  | [] => []
  | p :: L => p.c2 :: p.c1 :: cells L

theorem lt_cells (L : List P) (X : Tape) : lt L X = app (cells L) X := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [lt, cells, app_cons, ih]

/-- Whether the simulator, run for `n` steps, stands on the halting transition. -/
def haltsAt (n : Nat) (c : FCfg St) : Bool :=
  match fsteps n c with
  | none => false
  | some d => (fstep d).isNone

theorem halts_of_haltsAt {n : Nat} {c : FCfg St} (h : haltsAt n c = true) : Halts trans c.toCfg := by
  unfold haltsAt at h
  split at h
  · cases h
  · rename_i d hd
    refine ⟨n, d.toCfg, ?_, ?_⟩
    · exact (FCfg.steps_eq trans n c).trans (congrArg (Option.map FCfg.toCfg) hd)
    · refine (FCfg.step_eq trans d).trans ?_
      show Option.map FCfg.toCfg (fstep d) = none
      rw [Option.isNone_iff_eq_none.mp h]; rfl

/-- **A block of four words is not safe.** From this tape the machine halts, after 62,635 steps. -/
theorem fall_halts : Halts trans (cfgR .E (fourWords ++ fallRegion) [] blank) := by
  have h : haltsAt 62635 ⟨cells (fourWords ++ fallRegion), [], .E⟩ = true := by decide +kernel
  have h2 := halts_of_haltsAt h
  simpa only [FCfg.toCfg, cfgR, rt, lt_cells, app] using h2

end Round

end H151599

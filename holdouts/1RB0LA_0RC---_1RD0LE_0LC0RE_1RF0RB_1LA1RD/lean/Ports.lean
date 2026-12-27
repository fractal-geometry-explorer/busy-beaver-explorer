import Counter

/-!
# Ports of every length: the loops

A *port* is a letter `1011(011)^m…` or `111(011)^m…`, met where a defect stands in front of a run of digits `110`.
One call on it crosses the `011` blocks to the right (17 steps each, `loopR_C`) and later back to the left (11 steps
each, by `cross_l`). `PortsGen.lean` puts these loops together into the six port families, for every `m`.
-/

namespace H3919

open TM

theorem rotP (m : Nat) (R : Tape) :
    rep m [false, true, true] (app [false, true] R) = app [false, true] (rep m [true, false, true] R) :=
  (rep_rotate m [false, true] [true, false, true] [false, true, true] rfl R).symm

/-- C crosses `m` blocks `011` to the right (looking 2 cells ahead), 17 steps a block. -/
theorem loopR_C : ∀ (m : Nat) (L R : Tape),
    steps (17 * m) ⟨app [false, true, true] L, rep m [false, true, true] (app [false, true] R), .C⟩ =
      some ⟨app [false, true, true] (rep m [false, true, true] L), app [false, true] R, .C⟩
  | 0, L, R => rfl
  | m + 1, L, R => by
    have blk : steps 17 ⟨app [false, true, true] L, app [false, true, true] (app [false, true] (rep m [true, false, true] R)), .C⟩ =
        some ⟨app [false, true, true] (app [false, true, true] L), app [false, true] (rep m [true, false, true] R), .C⟩ := rfl
    rw [← rotP] at blk
    have ih := loopR_C m (app [false, true, true] L) R
    rw [rep_app_comm] at ih
    rw [rep_succ]
    exact steps_congr trans (by omega) (steps_seq trans blk ih)

end H3919

#print axioms H3919.loopR_C

import Level

/-!
# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---: the right half sends bit 1 forever

The level boundaries are between cells -3-4m and -2-4m (the start cell is 0).  Right of the first one sit a gate of
five cells (-2 to 2) and the counter `(1 0 0 0)^n 1 0 1 1`.  Seen from the left half, this right part only ever
sends the letters `c d e e` and expects `D A F A` back: the signal bit 1, again and again.  The fourth letter
costs a trip over the counter (`gateF`, written by `tools/py/bbtools/symtm.py`), which adds a block.

`round`: if the left tape answers the four letters as a settled level does (`Ans`, from `Level.lean`), one bit
later the right part is back in the same form with one more block.  `start`: the run from blank tape is in that form
after 51 steps.  `not_halts_of_good`: so the machine never halts if some property of left tapes holds at the start
and survives every bit (a left tape with it answers the four letters and keeps it).  The question is now only
about the left half under the all-ones signal.  Kernel only.
-/

namespace H52729

open TM

/-- The counter with `n` blocks, then blank tape. -/
def Rn (n : Nat) : Tape := rep n [true, false, false, false] (app [true, false, true, true] blank)

/-- The right part has just sent `c` to the left tape `L` (head on its first cell), with `n` blocks. -/
def cfgR (L : Tape) (n : Nat) : Config :=
  ⟨tail L, cons (L 0) (app [true, false, false, false, false] (Rn n)), .C⟩

theorem gateF (n : Nat) (L : Tape) :
    steps (16 * n + 48) ⟨L, cons false (cons true (cons true (cons false (cons false (rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))))))), .F⟩ = some ⟨L, cons true (cons false (cons false (cons false (cons false (cons true (cons false (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))))))))), .A⟩ := by
  have h0 : steps 5 ⟨L, cons false (cons true (cons true (cons false (cons false (rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))))))), .F⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (L))))), rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank))))))), .B⟩ := rfl
  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, false, false, false] R, .B⟩ = some ⟨app [] (app [true, true, true, false] L), R, .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [true, false, false, false] R, .B⟩ = some ⟨(rep n [true, true, true, false] L), R, .B⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((n) * 4) ⟨cons true (cons true (cons false (cons false (cons true (L))))), rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false (blank))))))), .B⟩ = some ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .B⟩ :=
    g1 (n) (cons true (cons true (cons false (cons false (cons true (L)))))) (cons true (cons false (cons true (cons true (cons false (cons false (blank)))))))
  have h2 : steps 14 ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (L)))))), cons true (cons false (cons true (cons true (cons false (cons false (blank)))))), .B⟩ = some ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (L)))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .E⟩ := rfl
  have c3 : ∀ L R : Tape, steps 4 ⟨app [true, true, true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true, false, false] R), .E⟩ := fun _ _ => rfl
  have g3 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, true, true, false] L, (cons false (R)), .E⟩ = some ⟨L, (cons false (rep n [false, true, false, false] R)), .E⟩ := fun n => cross_l trans c3 n
  have h3 : steps ((n) * 4) ⟨rep (n) [true, true, true, false] (cons true (cons true (cons false (cons false (cons true (L)))))), cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons false (rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .E⟩ :=
    g3 (n) (cons true (cons true (cons false (cons false (cons true (L)))))) (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))
  have h4 : steps 7 ⟨cons true (cons true (cons false (cons false (cons true (L))))), cons false (rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .E⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .A⟩ := rfl
  have c5 : ∀ L R : Tape, steps 4 ⟨app [] L, app [false, true, false, false] R, .A⟩ = some ⟨app [] (app [true, true, false, true] L), R, .A⟩ := fun _ _ => rfl
  have g5 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [false, true, false, false] R, .A⟩ = some ⟨(rep n [true, true, false, true] L), R, .A⟩ := fun n => cross_r trans c5 n
  have h5 : steps ((n) * 4) ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), rep (n) [false, true, false, false] (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))), .A⟩ = some ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons false (cons true (cons false (cons true (cons true (cons false (blank)))))), .A⟩ :=
    g5 (n) (cons true (cons true (cons false (cons true (cons false (cons true (L))))))) (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))
  have h6 : steps 16 ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons false (cons true (cons false (cons true (cons true (cons false (blank)))))), .A⟩ = some ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .A⟩ := rfl
  have c7 : ∀ L R : Tape, steps 4 ⟨app [true, true, false, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (app [false, false, true, false] R), .A⟩ := fun _ _ => rfl
  have g7 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [true, true, false, true] L, (cons true (R)), .A⟩ = some ⟨L, (cons true (rep n [false, false, true, false] R)), .A⟩ := fun n => cross_l trans c7 n
  have h7 : steps ((n) * 4) ⟨rep (n) [true, true, false, true] (cons true (cons true (cons false (cons true (cons false (cons true (L))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank)))))))), .A⟩ = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), cons true (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))), .A⟩ :=
    g7 (n) (cons true (cons true (cons false (cons true (cons false (cons true (L))))))) (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))
  have h8 : steps 6 ⟨cons true (cons true (cons false (cons true (cons false (cons true (L)))))), cons true (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))), .A⟩ = some ⟨L, cons true (cons false (cons false (cons false (cons false (cons true (cons false (rep (n) [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false (blank))))))))))))))), .A⟩ := rfl
  exact steps_congr trans (a := 5 + ((n) * 4 + (14 + ((n) * 4 + (7 + ((n) * 4 + (16 + ((n) * 4 + (6))))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (steps_seq trans h6 (steps_seq trans h7 (h8)))))))))

theorem rn_succ (n : Nat) :
    app [true, false] (rep n [false, false, true, false] (cons false (cons false (cons true (cons false
      (cons true (cons true (cons false blank)))))))) = app [true, false, false, false] (Rn n) := by
  have e := rep_rotate n [true, false] [false, false, true, false] [true, false, false, false] rfl
    (cons false (cons false (cons true (cons false (cons true (cons true (cons false blank)))))))
  rw [e, Rn, cons_false_blank]
  show rep n [true, false, false, false] (app [true, false, false, false] (app [true, false, true, true] blank))
    = app [true, false, false, false] (rep n [true, false, false, false] (app [true, false, true, true] blank))
  rw [rep_app_comm]; rfl

/-- After `e` answered `F`: the trip, and the right part sends `e` again with one more block. -/
theorem srcF (n : Nat) (L : Tape) :
    steps (16 * n + 49) ⟨L, app [false, true, true, false, false] (Rn n), .F⟩
      = some ⟨tail L, cons (L 0) (app [false, false, false, false, false] (Rn (n + 1))), .E⟩ := by
  have g := gateF n L
  have e1 : app [false, true, true, false, false] (Rn n) = cons false (cons true (cons true (cons false (cons false
      (rep (n) [true, false, false, false] (cons true (cons false (cons true (cons true (cons false (cons false
      (blank)))))))))))) := by
    simp only [Rn, app, cons_false_blank]
  rw [e1]
  have s1 : steps (16 * n + 48 + 1) _ = some ⟨tail L, cons (L 0) (cons false (cons false (cons false (cons false (cons false (app [true, false] (rep n [false, false, true, false] (cons false (cons false (cons true (cons false (cons true (cons true (cons false blank)))))))))))))), .E⟩ :=
    steps_seq trans g rfl
  rw [rn_succ] at s1
  exact steps_congr trans (by omega) s1

theorem src0 (L R : Tape) : steps 3 ⟨L, app [false, false, false, false, false] R, .A⟩
    = some ⟨tail L, cons (L 0) (app [true, false, false, false, false] R), .C⟩ := rfl
theorem src1 (L R : Tape) : steps 7 ⟨L, app [true, false, false, false, false] R, .D⟩
    = some ⟨tail L, cons (L 0) (app [true, true, true, false, false] R), .D⟩ := rfl
theorem src2 (L R : Tape) : steps 1 ⟨L, app [true, true, true, false, false] R, .A⟩
    = some ⟨tail L, cons (L 0) (app [false, true, true, false, false] R), .E⟩ := rfl

/-- One bit: the left tape answers `c d e e` with `D A F A`, and the right part gains a block. It takes at least `16 n + 60` steps. -/
theorem round (L0 L1 L2 L3 L4 : Tape) (n : Nat) (h1 : Ans .C .D L0 L1) (h2 : Ans .D .A L1 L2)
    (h3 : Ans .E .F L2 L3) (h4 : Ans .E .A L3 L4) :
    ∃ k, 16 * n + 60 ≤ k ∧ steps k (cfgR L0 n) = some (cfgR L4 (n + 1)) := by
  obtain ⟨k1, a1⟩ := h1 (app [true, false, false, false, false] (Rn n))
  obtain ⟨k2, a2⟩ := h2 (app [true, true, true, false, false] (Rn n))
  obtain ⟨k3, a3⟩ := h3 (app [false, true, true, false, false] (Rn n))
  obtain ⟨k4, a4⟩ := h4 (app [false, false, false, false, false] (Rn (n + 1)))
  have r := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
    (steps_seq trans a1 (src1 L1 _)) a2) (src2 L2 _)) a3) (srcF n L3)) a4) (src0 L4 _)
  exact ⟨_, by omega, r⟩

/-- The run from blank tape reaches the form after 51 steps, with the left tape `1` and no blocks. -/
theorem start : steps 51 (blankCfg .A) = some (cfgR (cons true blank) 0) := by
  have h := FCfg.steps_eq trans 51 (FCfg.blank St.A)
  have e : TM.fsteps trans 51 (FCfg.blank St.A)
      = some ⟨[], [true, true, false, false, false, false, true, false, true, true, false], .C⟩ := by decide +kernel
  rw [e] at h
  show TM.steps trans 51 (FCfg.blank St.A).toCfg = _
  rw [h]
  simp only [Option.map_some, FCfg.toCfg, cfgR, Rn, app, rep, cons_false_blank, tail_cons, cons_zero]

theorem not_halts_of_good (Good : Tape → Prop) (h0 : Good (cons true blank))
    (hs : ∀ L, Good L → ∃ L1 L2 L3 L4, Ans .C .D L L1 ∧ Ans .D .A L1 L2 ∧ Ans .E .F L2 L3 ∧ Ans .E .A L3 L4 ∧ Good L4) :
    ¬ Halts trans (blankCfg .A) := by
  have up : ∀ N, ∃ m, N ≤ m ∧ ∃ L n, Good L ∧ steps m (blankCfg .A) = some (cfgR L n) := by
    intro N
    induction N with
    | zero => exact ⟨51, by omega, _, 0, h0, start⟩
    | succ N ih =>
      obtain ⟨m, hm, L, n, hg, hr⟩ := ih
      obtain ⟨L1, L2, L3, L4, a1, a2, a3, a4, g4⟩ := hs L hg
      obtain ⟨k, hk, r⟩ := round L L1 L2 L3 L4 n a1 a2 a3 a4
      exact ⟨m + k, by omega, L4, n + 1, g4, steps_seq trans hr r⟩
  apply not_halts_of_forall
  exact forall_of_unbounded trans (fun m => ∃ L n, Good L ∧ steps m (blankCfg .A) = some (cfgR L n)) up
    (fun m ⟨L, n, _, h⟩ => ⟨_, h⟩)

end H52729

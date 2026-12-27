import Walls

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: a gap that is too short

`Walls.lean` needs the block behind the head to have a pair left for every sweep.  Here is what happens when it has none: the
sweep joins the front block, the empty one and the one after it into a single block (`turn_join`, `sweep_join`).  `sweeps_join` is a
whole gap that uses up the block behind it: `m` sweeps with that block, one that joins, and then the next block pays.  Kernel only.
-/

namespace H70977

open TM

/-! ### Joining blocks -/

/-- State C meets an empty block behind the front block: front, empty and next block become one. -/
theorem turn_join (l : List Bool) (a m : Nat) (bs : List Nat) :
    Reach (Sym.on ⟨l, [], a, .C⟩ (right (0 :: m :: bs))) (Sym.on ⟨l.tail, [l.headD false], a + 2 + m, .A⟩ (right bs)) := by
  let R := right bs
  have h1 := c_right a (app l blank) (right (0 :: m :: bs))
  have h2 : steps 3 ⟨rep a [true, false] (app l blank), right (0 :: m :: bs), .C⟩ =
      some ⟨cons false (rep a [true, false] (app l blank)), app [true] (cons true (cons false (rep m [true, false] R))), .A⟩ := rfl
  have e : cons false (rep a [true, false] (app l blank)) = rep a [false, true] (cons false (app l blank)) :=
    rep_rotate a [false] [true, false] [false, true] rfl (app l blank)
  have c : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ =
      some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h3 := cross_l H70977.trans c a (cons false (app l blank)) (rep (m + 1) [true, false] R)
  rw [← rep_add] at h3
  have h4 : steps 2 ⟨cons false (app l blank), app [true] (rep (a + (m + 1)) [true, false] R), .A⟩ =
      some ⟨tail (app l blank), cons (app l blank 0) (rep (a + (m + 1) + 1) [true, false] R), .A⟩ := rfl
  rw [e] at h2
  have h := steps_seq H70977.trans h1 (steps_seq H70977.trans h2 (steps_seq H70977.trans h3 h4))
  have e0 := app_headD l
  refine ⟨_, h.trans ?_⟩
  rw [e0, show a + (m + 1) + 1 = a + 2 + m by omega]; rfl

/-- A sweep that finds the block behind it empty: the three blocks become one. -/
theorem sweep_join (z n m : Nat) (A : List Bool) (bs : List Nat) :
    Reach ((enter (z + 4) A n).on (right (0 :: m :: bs))) ((enter z A (n + 4 + m)).on (right bs)) := by
  have h1 : Reach ((enter (z + 4) A n).on (right (0 :: m :: bs)))
      (Sym.on ⟨true :: false :: true :: false :: true :: left z A, [], n, .C⟩ (right (0 :: m :: bs))) := by
    rw [enter_on]
    refine ⟨35, ?_⟩
    show _ = some (Cfg.mk (app [true, false, true, false, true, false, true, true, true, false, true]
      (app (List.replicate z false ++ A) blank)) _ _)
    rw [app_replicate]; rfl
  have h2 := turn_join (true :: false :: true :: false :: true :: left z A) n m bs
  have h3 : Reach (Sym.on ⟨false :: true :: false :: true :: left z A, [true], n + 2 + m, .A⟩ (right bs))
      ((enter z A (n + 2 + m + 2)).on (right bs)) := ⟨4, rfl⟩
  rw [show n + 2 + m + 2 = n + 4 + m by omega] at h3
  exact h1.trans (h2.trans h3)

/-- A gap of `z + 4 (k + 1 + m)` zeros behind a block of only `m` pairs: after `m` sweeps the block is used up, the next sweep joins it with the
block after it, and the remaining `k` sweeps are paid by the block after that. -/
theorem sweeps_join (m k z n m2 m3 : Nat) (A : List Bool) (bs : List Nat) :
    Reach ((enter (z + 4 * (k + 1 + m)) A n).on (right (m :: m2 :: (m3 + k) :: bs)))
      ((enter z A (n + 3 * m + 4 + m2 + 3 * k)).on (right (m3 :: bs))) := by
  have h1 := sweeps m (z + 4 * k + 4) n 0 A (m2 :: (m3 + k) :: bs)
  rw [Nat.zero_add, show z + 4 * k + 4 + 4 * m = z + 4 * (k + 1 + m) by omega] at h1
  exact h1.trans ((sweep_join (z + 4 * k) (n + 3 * m) m2 A ((m3 + k) :: bs)).trans
    (sweeps k z (n + 3 * m + 4 + m2) m3 A bs))

end H70977

import Rounds

/-!
# 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB: every kind of sweep, for lists of any length

At a record the tape is `0^inf D> 0 X` where `X` is a list of blocks `(10)^n` separated by `s = 01100`, up to the first
place, the *junction*, where the next cells are neither a block nor `s`.  With `R` the rest of the tape, any at all:

* junction `11 R` after `(10)^b`: it becomes `(10)^b 10 R`;
* junction `010 R`: it becomes `(10)^b 101 R`;
* junction `00 R` (after a block of at least 2): the junction's block loses 2 and `s 1 R` follows.

In all three the separator before the junction's block gives that block two words, the first block of the tape pays
one, and the blocks between come back unchanged.  The start of the list has three cases: first block at least 2
(`home_two`), 1 (`home_one`) or 0 (`home_zero`, where the first separator turns into a junction `1`).  So "the
junction crosses a separator" and "the first block runs out" are instances of the same three rules, not further
cases.  The blocks between must be at least 2.  `cluster_halts` gives junctions that halt.
-/

namespace H166700

open TM

/-- The block `(10)^n`, read left to right. -/
abbrev bl (n : Nat) (Z : Tape) : Tape := rep n [true, false] Z
/-- The block `(10)^n` on the left of the head, nearest cell first. -/
abbrev lbl (n : Nat) (M : Tape) : Tape := rep n [false, true] M
/-- The separator `01100`. -/
abbrev sp (Z : Tape) : Tape := app [false, true, true, false, false] Z
/-- What `D` leaves of a separator on its way right: `11010`, nearest cell first. -/
abbrev sp' (M : Tape) : Tape := app [false, true, false, true, true] M

/-- `D` on its way right, reading 0. -/
abbrev out (M Z : Tape) : Config := ⟨M, cons false Z, .D⟩
/-- `D` on its way back left, reading 1. -/
abbrev back (M Y : Tape) : Config := ⟨M, cons true Y, .D⟩

/-- The blocks `d + 2` between separators: `s (10)^(d1+2) s ... (10)^(dk+2) s Z`. -/
def mid : List Nat → Tape → Tape
  | [], Z => sp Z
  | d :: ds, Z => sp (bl (d + 2) (mid ds Z))

/-- The same after `D` has passed, on the left of the head. -/
def mid' : List Nat → Tape → Tape
  | [], M => sp' M
  | d :: ds, M => mid' ds (lbl (d + 2) (sp' M))

/-- `mid` without its first separator. -/
def mid₀ : List Nat → Tape → Tape
  | [], Z => Z
  | d :: ds, Z => bl (d + 2) (mid ds Z)

/-- `c` reaches `c'`. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.trans {a b c : Config} : Reach a b → Reach b c → Reach a c
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, steps_seq H166700.trans h k⟩

theorem out_block (n : Nat) (M Z : Tape) : Reach (out M (bl n Z)) (out (lbl n M) Z) := by
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [false, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ :=
    fun _ _ => rfl
  have h := cross_r H166700.trans c n M (cons false Z)
  have e : cons false (bl n Z) = rep n [false, true] (cons false Z) :=
    rep_rotate n [false] [true, false] [false, true] rfl Z
  rw [← e] at h
  exact ⟨_, h⟩

theorem out_sp (M Z : Tape) : Reach (out M (sp Z)) (out (sp' M) Z) := ⟨15, rfl⟩

theorem out_mid : ∀ (ds : List Nat) (M Z : Tape), Reach (out M (mid ds Z)) (out (mid' ds M) Z)
  | [], M, Z => out_sp M Z
  | d :: ds, M, Z => (out_sp M _).trans ((out_block (d + 2) _ _).trans (out_mid ds _ Z))

theorem back_block (n : Nat) (M Y : Tape) : Reach (back (lbl n M) Y) (back M (bl n Y)) := by
  have c : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .D⟩ =
      some ⟨L, app [true] (app [true, false] R), .D⟩ := fun _ _ => rfl
  exact ⟨_, cross_l H166700.trans c n M Y⟩

theorem back_sp (M Y : Tape) : Reach (back (sp' (lbl 2 M)) Y) (back M (sp (bl 2 Y))) := ⟨9, rfl⟩

/-- On the way back every separator takes two words from the block before it and gives two to the block after it. -/
theorem back_mid : ∀ (ds : List Nat) (M Y : Tape), Reach (back (mid' ds (lbl 2 M)) Y) (back M (mid ds (bl 2 Y)))
  | [], M, Y => back_sp M Y
  | d :: ds, M, Y => by
    have h1 : Reach (back (mid' (d :: ds) (lbl 2 M)) Y) (back (lbl d (sp' (lbl 2 M))) (mid ds (bl 2 Y))) :=
      back_mid ds (lbl d (sp' (lbl 2 M))) Y
    exact h1.trans ((back_block d _ _).trans (back_sp M _))

/-! ## The left end of the tape -/

theorem home_single (n : Nat) (Y : Tape) : Reach (back (lbl n blank) Y) (out blank (bl (n + 1) Y)) :=
  (back_block n blank Y).trans ⟨2, rfl⟩

/-- First block `a + 2`: it pays one word. -/
theorem home_two (a : Nat) (ds : List Nat) (Y : Tape) :
    Reach (back (mid' ds (lbl (a + 2) blank)) Y) (out blank (bl (a + 1) (mid ds (bl 2 Y)))) := by
  have h : Reach (back (mid' ds (lbl (a + 2) blank)) Y) (back (lbl a blank) (mid ds (bl 2 Y))) :=
    back_mid ds (lbl a blank) Y
  exact h.trans (home_single a _)

theorem back_mid₀ : ∀ (ds : List Nat) (M Y : Tape), ∃ Y',
    Reach (back (mid' ds M) Y) (back (sp' M) Y') ∧ bl 2 Y' = mid₀ ds (bl 2 Y)
  | [], M, Y => ⟨Y, ⟨0, rfl⟩, rfl⟩
  | d :: ds, M, Y => by
    have h1 : Reach (back (mid' (d :: ds) M) Y) (back (lbl d (sp' M)) (mid ds (bl 2 Y))) :=
      back_mid ds (lbl d (sp' M)) Y
    exact ⟨_, h1.trans (back_block d _ _), rfl⟩

/-- First block 1: it becomes 0. -/
theorem home_one (ds : List Nat) (Y : Tape) :
    Reach (back (mid' ds (lbl 1 blank)) Y) (out blank (mid ds (bl 2 Y))) := by
  obtain ⟨Y', h, e⟩ := back_mid₀ ds (lbl 1 blank) Y
  have h2 : Reach (back (sp' (lbl 1 blank)) Y') (out blank (sp (bl 2 Y'))) := ⟨9, rfl⟩
  have h3 := h.trans h2
  rw [e] at h3
  cases ds <;> exact h3

/-- First block 0: the first separator turns into `(10)^2 1`, so the next junction is there. -/
theorem home_zero (ds : List Nat) (Y : Tape) :
    Reach (back (mid' ds blank) Y) (out blank (bl 2 (cons true (mid₀ ds (bl 2 Y))))) := by
  obtain ⟨Y', h, e⟩ := back_mid₀ ds blank Y
  have h2 : Reach (back (sp' blank) Y') (out blank (bl 2 (cons true (bl 2 Y')))) := ⟨15, rfl⟩
  have h3 := h.trans h2
  rw [e] at h3
  exact h3

/-! ## The junction -/

/-- A junction `w`, met after `(10)^b`, sends `D` back with `Y` on its right, whatever is on the left. -/
def Junction (b : Nat) (W Y : Tape) : Prop := ∀ M, Reach (out M (bl b W)) (back M Y)

theorem junction_11 (b : Nat) (R : Tape) : Junction b (app [true, true] R) (bl b (app [true, false] R)) := fun M =>
  (out_block b M _).trans (Reach.trans ⟨4, rfl⟩ (back_block b M _))

theorem junction_010 (b : Nat) (R : Tape) :
    Junction b (app [false, true, false] R) (bl b (app [true, false, true] R)) := fun M =>
  (out_block b M _).trans (Reach.trans ⟨8, rfl⟩ (back_block b M _))

theorem junction_00 (b : Nat) (R : Tape) :
    Junction (b + 2) (app [false, false] R) (bl b (sp (cons true R))) := fun M =>
  (out_block (b + 2) M _).trans (Reach.trans ⟨8, rfl⟩ (back_block b M _))

/-! ## The sweeps: any junction with any start of the list -/

variable {b : Nat} {W Y : Tape}

/-- The junction is in the first block. -/
theorem sweep_first (h : Junction b W Y) : Reach (out blank (bl b W)) (out blank (bl 1 Y)) :=
  (h blank).trans ⟨2, rfl⟩

/-- First block `a + 2`, any number of blocks (of at least 2) before the junction's block. -/
theorem sweep_two (h : Junction b W Y) (a : Nat) (ds : List Nat) :
    Reach (out blank (bl (a + 2) (mid ds (bl b W)))) (out blank (bl (a + 1) (mid ds (bl 2 Y)))) :=
  (out_block _ _ _).trans ((out_mid ds _ _).trans ((h _).trans (home_two a ds Y)))

theorem sweep_one (h : Junction b W Y) (ds : List Nat) :
    Reach (out blank (bl 1 (mid ds (bl b W)))) (out blank (mid ds (bl 2 Y))) :=
  (out_block _ _ _).trans ((out_mid ds _ _).trans ((h _).trans (home_one ds Y)))

theorem sweep_zero (h : Junction b W Y) (ds : List Nat) :
    Reach (out blank (mid ds (bl b W))) (out blank (bl 2 (cons true (mid₀ ds (bl 2 Y))))) :=
  (out_mid ds _ _).trans ((h _).trans (home_zero ds Y))

/-! ## Junctions that halt -/

/-- `<0> 1 <0> 1 <0> 1 <1> 0` after a separator `0`, followed by `001 R`, halts whatever is around it. -/
theorem cluster_run (M R : Tape) :
    TM.Halts H166700.trans (out M (app [false, true, true, true, true, false, false, false, false, true] R)) :=
  ⟨60, _, rfl, rfl⟩

theorem halts_of_reach {c c' : Config} : Reach c c' → TM.Halts H166700.trans c' → TM.Halts H166700.trans c
  | ⟨_, h⟩, ⟨_, _, h₁, h₂⟩ => ⟨_, _, steps_seq H166700.trans h h₁, h₂⟩

/-- **A halting family**: any list of blocks before the cluster, any tape after it. -/
theorem cluster_halts (a b : Nat) (ds : List Nat) (R : Tape) :
    TM.Halts H166700.trans (out blank (bl a (mid ds (bl b
      (app [false, true, true, true, true, false, false, false, false, true] R))))) :=
  halts_of_reach ((out_block _ _ _).trans ((out_mid ds _ _).trans (out_block _ _ _))) (cluster_run _ R)

/-- The same cluster followed by an empty block, a separator and the final `1` of the tape. -/
theorem cluster_end_halts (a b : Nat) (ds : List Nat) :
    TM.Halts H166700.trans (out blank (bl a (mid ds (bl b
      (app [false, true, true, true, true, false, false, false, true, true, false, false, true] blank))))) :=
  halts_of_reach ((out_block _ _ _).trans ((out_mid ds _ _).trans (out_block _ _ _))) ⟨112, _, rfl, rfl⟩

end H166700

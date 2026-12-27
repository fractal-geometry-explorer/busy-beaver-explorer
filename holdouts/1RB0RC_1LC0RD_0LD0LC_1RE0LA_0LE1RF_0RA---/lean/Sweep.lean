import Walls

set_option maxRecDepth 100000

/-!
# One sweep over any number of carried walls

A sample tape is `0^inf D> (1000)^(x+1) …`. A sweep crosses the first run, carries through every wall `10011` it
meets (each one becomes `10010`), *bounces* at the first other wall, and comes back to the left end. Here the sweep is
cut into pieces that hold for every tape around them (`s_*`), and the pieces are chained by induction over the list
of carried walls (`right_pass`, `ret`).
-/

namespace H144992

open TM

/-- `c` = `1000` (a block), `cp` = `0001`, `p` = `0101`, `q` = `1010`. -/
abbrev c : List Bool := [true, false, false, false]
abbrev cp : List Bool := [false, false, false, true]
abbrev p : List Bool := [false, true, false, true]
abbrev q : List Bool := [true, false, true, false]

/-- `c` reaches `c'`. -/
def Reach (a b : Config) : Prop := ∃ t, steps t a = some b

theorem Reach.tr {a b d : Config} (h1 : Reach a b) (h2 : Reach b d) : Reach a d := by
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  exact ⟨_, steps_seq trans e1 e2⟩

theorem Reach.of {a b : Config} {t : Nat} (h : steps t a = some b) : Reach a b := ⟨t, h⟩

/-- `c` reaches `c'` in at least one step. -/
def Reach1 (a b : Config) : Prop := ∃ t, steps (t + 1) a = some b

theorem Reach1.tr {a b d : Config} (h1 : Reach1 a b) (h2 : Reach b d) : Reach1 a d := by
  obtain ⟨t1, e1⟩ := h1
  obtain ⟨t2, e2⟩ := h2
  exact ⟨t1 + t2, steps_congr trans (by omega) (steps_seq trans e1 e2)⟩

theorem Reach1.reach {a b : Config} (h : Reach1 a b) : Reach a b := ⟨_, h.choose_spec⟩

/-! The pieces. -/

theorem s_start (R : Tape) : steps 11 ⟨blank, app c R, .D⟩ =
    some ⟨app [false, true, false, true] blank, app [false, false, false] R, .D⟩ := rfl
theorem s_rg (L R : Tape) : steps 6 ⟨app [] L, app cp R, .D⟩ = some ⟨app [] (app p L), R, .D⟩ := rfl
theorem s_rw3 (L R : Tape) : steps 13 ⟨L, app [false, false, false, true, false, false, true, true] R, .D⟩ =
    some ⟨app [true, false, true, false, true] L, app [false, false, false] R, .D⟩ := rfl
theorem s_lg (L R : Tape) : steps 6 ⟨app q L, app [false, false] R, .A⟩ =
    some ⟨L, app [false, false] (app cp R), .A⟩ := rfl
theorem s_lw3 (L R : Tape) : steps 17 ⟨app [true, false, true, true, false, true, false, true] L, app [false, false] R, .A⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, false, true] R, .A⟩ := rfl
theorem s_end (R : Tape) : steps 11 ⟨app [true, false, true, false, true, false, true] blank, app [false, false] R, .A⟩ =
    some ⟨blank, app [true, false, false, false, true, false, false, false, true] R, .D⟩ := rfl

/-- The bounces: `1001` followed by `10`, `1001100`, `100110`, `10010` followed by a block, and `0` followed by a
block with a block on its left. -/
theorem b_w0 (L R : Tape) : steps 33 ⟨L, app [false, false, false, true, false, false, true, true, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, true] R, .A⟩ := rfl
theorem b_w1 (L R : Tape) : steps 33 ⟨L, app [false, false, false, true, false, false, true, true, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, true, false] R, .A⟩ := rfl
theorem b_w4 (L R : Tape) : steps 33 ⟨L, app [false, false, false, true, false, false, true, false, true, false, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, false, true, false, false, true] R, .A⟩ := rfl
theorem b_z (L R : Tape) : steps 9 ⟨app p L, app [false, false, false, false, true, false, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, true, false, false, false] R, .A⟩ := rfl

theorem hb_w0 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, false, true, true, false]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, true, true]) R, .A⟩ := .of (b_w0 L R)
theorem hb_w1 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, false, true, true, false, false]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, true, true, false]) R, .A⟩ := .of (b_w1 L R)
theorem hb_w4 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, false, true, false, true, false, false, false]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, false, true, false, false, true]) R, .A⟩ := .of (b_w4 L R)

/-! Rotations. -/

theorem rot_c (n : Nat) (Y : Tape) : app [false, false, false] (rep n c Y) = rep n cp (app [false, false, false] Y) :=
  rep_rotate n [false, false, false] c cp rfl Y
theorem rot_p (n : Nat) (M : Tape) : app [true, false, true] (rep n p M) = rep n q (app [true, false, true] M) :=
  rep_rotate n [true, false, true] p q rfl M
theorem rot_1 (n : Nat) (Y : Tape) : app [true] (rep n cp Y) = rep n c (app [true] Y) :=
  rep_rotate n [true] cp c rfl Y

/-- Crossing `n` blocks to the right in `D`, and to the left in `A`. -/
theorem cross_gap_r (n : Nat) (L R : Tape) : Reach ⟨L, app [false, false, false] (rep n c R), .D⟩
    ⟨rep n p L, app [false, false, false] R, .D⟩ := by
  rw [rot_c]; exact .of (cross_r trans s_rg n L (app [false, false, false] R))
theorem cross_gap_l (n : Nat) (M R : Tape) : Reach ⟨app [true, false, true] (rep n p M), app [false, false] R, .A⟩
    ⟨app [true, false, true] M, app [false, false] (rep n cp R), .A⟩ := by
  rw [rot_p]; exact .of (cross_l trans s_lg n (app [true, false, true] M) R)

/-! The tape on both sides during a sweep. -/

/-- Walls `w` with the gaps after them: `w (1000)^g₁ w (1000)^g₂ … Z`. -/
def CH (w : List Bool) : List Nat → Tape → Tape
  | [], Z => Z
  | g :: gs, Z => app w (rep g c (CH w gs Z))

abbrev w3 : List Bool := [true, false, false, true, true]
abbrev w4 : List Bool := [true, false, false, true, false]

/-- The left part on the way right, nearest gap first, after the first run of `x + 1` blocks. -/
def LT (ns : List Nat) (x : Nat) : Tape :=
  ns.foldr (fun n M => rep n p (app [true, false, true, false, true] M)) (rep x p (app [false, true, false, true] blank))

/-- The right part on the way back. -/
def RO (ns : List Nat) (R : Tape) : Tape := ns.foldl (fun R n => app [false, false, true, false, true] (rep n cp R)) R

theorem right_start (x : Nat) (R : Tape) : Reach1 ⟨blank, rep (x + 1) c R, .D⟩ ⟨LT [] x, app [false, false, false] R, .D⟩ :=
  Reach1.tr ⟨10, s_start (rep x c R)⟩ (cross_gap_r x _ R)

theorem right_pass (x : Nat) (Z : Tape) : ∀ (gs ns : List Nat),
    Reach ⟨LT ns x, app [false, false, false] (CH w3 gs Z), .D⟩ ⟨LT (gs.reverse ++ ns) x, app [false, false, false] Z, .D⟩
  | [], ns => ⟨0, rfl⟩
  | g :: gs, ns => by
    have h1 := Reach.of (s_rw3 (LT ns x) (rep g c (CH w3 gs Z)))
    have h2 := cross_gap_r g (app [true, false, true, false, true] (LT ns x)) (CH w3 gs Z)
    have h3 := right_pass x Z gs (g :: ns)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h1.tr (h2.tr h3)

theorem ret (x : Nat) : ∀ (ns : List Nat) (R : Tape),
    Reach ⟨app [true, false, true] (LT ns x), app [false, false] R, .A⟩
      ⟨blank, app [true, false, false, false, true, false, false, false, true] (rep x cp (RO ns R)), .D⟩
  | [], R => (cross_gap_l x _ R).tr (.of (s_end (rep x cp R)))
  | n :: ns, R => by
    have h1 := cross_gap_l n (app [true, false, true, false, true] (LT ns x)) R
    have h2 := Reach.of (s_lw3 (LT ns x) (rep n cp R))
    have h3 := ret x ns (app [false, false, true, false, true] (rep n cp R))
    exact h1.tr (h2.tr h3)

theorem readout (x : Nat) (Y : Tape) :
    app [true, false, false, false, true, false, false, false, true] (rep x cp Y) = rep (x + 2) c (app [true] Y) := by
  show app c (app c (app [true] (rep x cp Y))) = _
  rw [rot_1]; rfl

theorem ro_read : ∀ (gs : List Nat) (R : Tape), app [true] (RO gs.reverse R) = CH w4 gs (app [true] R)
  | [], _ => rfl
  | g :: gs, R => by
    have ih := ro_read gs R
    simp only [RO, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [show ∀ Y, app [true] (app [false, false, true, false, true] Y) = app [true, false, false, true, false] (app [true] Y)
      from fun _ => rfl, rot_1, ih]
    rfl

/-- **A sweep over any number of carried walls**, for any bounce `u → 1 u''` that holds for every tape around it. -/
theorem sweep {u u'' : List Bool}
    (hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [true, false, true] L, app ([false, false] ++ u'') R, .A⟩)
    (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app u R)), .D⟩ ⟨blank, rep (x + 2) c (CH w4 gs (app (true :: u'') R)), .D⟩ := by
  have h1 := right_start x (CH w3 gs (app u R))
  have h2 := right_pass x (app u R) gs []
  have h3 := hb (LT (gs.reverse ++ []) x) R
  have h4 := ret x (gs.reverse ++ []) (app u'' R)
  rw [List.append_nil] at h2 h3 h4
  rw [readout, ro_read] at h4
  exact h1.tr (h2.tr (h3.tr h4))

/-- The bounce at a single `0` (left by an overflow) takes a block from the run on its left: here the first run. -/
theorem sweep_z0 (h : Nat) (R : Tape) :
    Reach1 ⟨blank, rep (h + 2) c (app [false, true, false, false, false] R), .D⟩
      ⟨blank, rep (h + 2) c (app [true, false, false, true, true, false, false, false] R), .D⟩ := by
  have h1 := right_start (h + 1) (app [false, true, false, false, false] R)
  have h2 := Reach.of (b_z (LT [] h) R)
  have h3 := ret h [] (app [false, false, true, true, false, false, false] R)
  rw [readout] at h3
  exact h1.tr (h2.tr h3)

/-- The bounce at a single `0` after carried walls: it takes a block from the last carried gap. -/
theorem sweep_z (x g : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 (gs ++ [g + 1]) (app [false, true, false, false, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 (gs ++ [g]) (app [true, false, false, true, true, false, false, false] R)), .D⟩ := by
  have h1 := right_start x (CH w3 (gs ++ [g + 1]) (app [false, true, false, false, false] R))
  have h2 := right_pass x (app [false, true, false, false, false] R) (gs ++ [g + 1]) []
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.append_nil] at h2
  have h3 := Reach.of (b_z (LT (g :: gs.reverse) x) R)
  have h4 := ret x (g :: gs.reverse) (app [false, false, true, true, false, false, false] R)
  have e2 : ∀ Y, app [true] (RO (g :: gs.reverse) Y) = CH w4 (gs ++ [g]) (app [true] Y) := fun Y => by
    rw [show g :: gs.reverse = (gs ++ [g]).reverse by simp]; exact ro_read _ _
  rw [readout, e2] at h4
  exact h1.tr (h2.tr (h3.tr h4))

/-! The ordinary sweeps in wall language: the walls `10011` met first become `10010`, and the first other wall moves
one step on its cycle `1001 → 1001100 → 100110 → 10011 → 10010 → 1001`, for any gaps (even empty ones between the
carried walls) and any tape after. -/

/-- `1001` followed by `10` (a block, or a wall: a merger) becomes `10011` followed by the rest. -/
theorem chain_w0 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, true, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, true, true] R)), .D⟩ := sweep hb_w0 x gs R

/-- `1001100` becomes `100110`. -/
theorem chain_w1 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, true, false, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, true, true, false] R)), .D⟩ := sweep hb_w1 x gs R

/-- `100110` becomes `10011` (the same cells as `1001` followed by `10`). -/
theorem chain_w2 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, true, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, true, true] R)), .D⟩ := chain_w0 x gs R

/-- `10010` followed by a block becomes a block followed by `1001`: the block moves to the gap on its left. -/
theorem chain_w4 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, false, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, false, true, false, false, true] R)), .D⟩ := sweep hb_w4 x gs R

/-- The bounce at a `0` right after a carried wall `10011`: the wall is not carried after all, and the `0` joins it
(`10011 0 → 10011`). This one rule is the step `1001 → 1001100 → 100110 → 10011` (read as `10011` followed by `000`,
`00`, `0`), and it covers merger words made of such walls too. -/
theorem b_m0 (L R : Tape) : steps 20 ⟨app [true, false, true, false, true] L, app [false, false, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, true] R, .A⟩ := rfl

theorem CH_append (w : List Bool) (g : Nat) (Z : Tape) : ∀ gs : List Nat,
    CH w (gs ++ [g]) Z = CH w gs (app w (rep g c Z))
  | [] => rfl
  | h :: gs => congrArg (fun T => app w (rep h c T)) (CH_append w g Z gs)

/-- **The common sweep**: carried walls, then a wall `10011` followed by `0`; the carried walls become `10010` and the
last one stays `10011`, eating the `0`. -/
theorem sweep_m0 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, true, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, true, true] R)), .D⟩ := by
  have e : CH w3 gs (app [true, false, false, true, true, false] R) = CH w3 (gs ++ [0]) (app [false] R) := by
    rw [CH_append]; rfl
  rw [e]
  have h1 := right_start x (CH w3 (gs ++ [0]) (app [false] R))
  have h2 := right_pass x (app [false] R) (gs ++ [0]) []
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.append_nil] at h2
  have h3 := Reach.of (b_m0 (LT gs.reverse x) R)
  have h4 := ret x gs.reverse (app [false, false, true, true] R)
  rw [readout, ro_read] at h4
  exact h1.tr (h2.tr (h3.tr h4))

/-! Rare merger bounces (each seen a few times in 10^10 steps). -/

theorem b_w4w3 (L R : Tape) : steps 37 ⟨L, app [false, false, false, true, false, false, true, false, true, false, false, true, true] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, false, true, false, false, false, true] R, .A⟩ := rfl
theorem hb_w4w3 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, false, true, false, true, false, false, true, true]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, false, true, false, false, false, true]) R, .A⟩ := .of (b_w4w3 L R)
/-- `1001010011` becomes `100010001`. -/
theorem chain_w4w3 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, false, true, true] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, false, true, false, false, false, true] R)), .D⟩ := sweep hb_w4w3 x gs R

theorem b_w4w4 (L R : Tape) : steps 55 ⟨L, app [false, false, false, true, false, false, true, false, true, false, false, true, false, true, false, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, false, true, false, false, false, true, false, false, true, true] R, .A⟩ := rfl
theorem hb_w4w4 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, false, true, false, true, false, false, true, false, true, false, false, false]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, false, true, false, false, false, true, false, false, true, true]) R, .A⟩ := .of (b_w4w4 L R)
/-- `10010100101000` becomes `1000100010011`. -/
theorem chain_w4w4 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, false, true, false, true, false, false, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, false, true, false, false, false, true, false, false, true, true] R)), .D⟩ := sweep hb_w4w4 x gs R

theorem b_one1 (L R : Tape) : steps 7 ⟨L, app [false, false, false, true, true] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false] R, .A⟩ := rfl
theorem hb_one1 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, true]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ []) R, .A⟩ := .of (b_one1 L R)
/-- `11` becomes `1`. -/
theorem chain_one1 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, true] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true] R)), .D⟩ := sweep hb_one1 x gs R

theorem b_m101 (L R : Tape) : steps 25 ⟨L, app [false, false, false, true, false, true, false, false, false] R, .D⟩ =
    some ⟨app [true, false, true] L, app [false, false, false, false, true, true] R, .A⟩ := rfl
theorem hb_m101 (L R : Tape) : Reach ⟨L, app ([false, false, false] ++ [true, false, true, false, false, false]) R, .D⟩
    ⟨app [true, false, true] L, app ([false, false] ++ [false, false, true, true]) R, .A⟩ := .of (b_m101 L R)
/-- `101000` becomes `10011`. -/
theorem chain_m101 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, true, false, false, false] R)), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 gs (app [true, false, false, true, true] R)), .D⟩ := sweep hb_m101 x gs R

/-! The overflow: every wall the sweep meets is `10011`, and it reaches the final `1001` before blank tape. The head
comes back in state `D` instead, turning each carried wall into a single `0` with one more block on its left, and a new
lowest digit `1001` is born at the left end. -/

theorem o_bounce (L : Tape) : steps 26 ⟨L, app [false, false, false, true, false, false, true] blank, .D⟩ =
    some ⟨app [false, true] L, app [true, false, false, false, true, false, false, true] blank, .D⟩ := rfl
theorem o_p (L R : Tape) : steps 6 ⟨app p L, app [true] R, .D⟩ = some ⟨L, app [true] (app cp R), .D⟩ := rfl
theorem o_m (L R : Tape) : steps 7 ⟨app [false, true, true, false, true] L, app [true] R, .D⟩ =
    some ⟨L, app [true] (app [false, false, false, false, true] R), .D⟩ := rfl
theorem o_end (R : Tape) : steps 14 ⟨app [false, true] blank, app [true] R, .D⟩ =
    some ⟨blank, app [true, false, false, true, true] R, .D⟩ := rfl

theorem rot_01 (n : Nat) (M : Tape) : app [false, true] (rep n p M) = rep n p (app [false, true] M) :=
  rep_rotate n [false, true] p p rfl M

theorem o_gap (n : Nat) (M R : Tape) : Reach ⟨app [false, true] (rep n p M), app [true] R, .D⟩
    ⟨app [false, true] M, app [true] (rep n cp R), .D⟩ := by
  rw [rot_01]; exact .of (cross_l trans o_p n (app [false, true] M) R)

/-- The right part on the way back of an overflow. -/
def VO (ns : List Nat) (R : Tape) : Tape := ns.foldl (fun R n => app [false, false, false, false, true] (rep n cp R)) R

theorem o_ret (x : Nat) : ∀ (ns : List Nat) (R : Tape),
    Reach ⟨app [false, true] (LT ns x), app [true] R, .D⟩
      ⟨blank, app [true, false, false, true, true] (app cp (rep x cp (VO ns R))), .D⟩
  | [], R => by
    have h1 := o_gap x (app [false, true, false, true] blank) R
    have h2 := Reach.of (o_p (app [false, true] blank) (rep x cp R))
    have h3 := Reach.of (o_end (app cp (rep x cp R)))
    exact h1.tr (h2.tr h3)
  | n :: ns, R => by
    have h1 := o_gap n (app [true, false, true, false, true] (LT ns x)) R
    have h2 := Reach.of (o_m (app [false, true] (LT ns x)) (rep n cp R))
    have h3 := o_ret x ns (app [false, false, false, false, true] (rep n cp R))
    exact h1.tr (h2.tr h3)

/-- Walls `0` with one more block before each: `1000 0 (1000)^g₁ 1000 0 (1000)^g₂ … Z`. -/
def CHO : List Nat → Tape → Tape
  | [], Z => Z
  | g :: gs, Z => app [true, false, false, false, false] (rep g c (CHO gs Z))

theorem vo_read : ∀ (gs : List Nat) (R : Tape), app [true] (VO gs.reverse R) = CHO gs (app [true] R)
  | [], _ => rfl
  | g :: gs, R => by
    have ih := vo_read gs R
    simp only [VO, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [show ∀ Y, app [true] (app [false, false, false, false, true] Y) = app [true, false, false, false, false] (app [true] Y)
      from fun _ => rfl, rot_1, ih]
    rfl

/-- **The overflow sweep**: `(1000)^(x+1) (10011 (1000)^gᵢ)… 1001 0^inf` becomes
`1001 (1000)^(x+1) (1000 0 (1000)^gᵢ)… 1000 1001 0^inf`. -/
theorem sweep_overflow (x : Nat) (gs : List Nat) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true] blank)), .D⟩
      ⟨blank, app [true, false, false, true] (rep (x + 1) c (CHO gs (app [true, false, false, false, true, false, false, true] blank))), .D⟩ := by
  have h1 := right_start x (CH w3 gs (app [true, false, false, true] blank))
  have h2 := right_pass x (app [true, false, false, true] blank) gs []
  rw [List.append_nil] at h2
  have h3 := Reach.of (o_bounce (LT gs.reverse x))
  have h4 := o_ret x gs.reverse (app [false, false, false, true, false, false, true] blank)
  have e : app [true, false, false, true, true] (app cp (rep x cp (VO gs.reverse (app [false, false, false, true, false, false, true] blank)))) =
      app [true, false, false, true] (rep (x + 1) c (CHO gs (app [true, false, false, false, true, false, false, true] blank))) := by
    show app [true, false, false, true] (app [true] (rep (x + 1) cp _)) = _
    rw [rot_1, vo_read]; rfl
  rw [e] at h4
  exact h1.tr (h2.tr (h3.tr h4))

/-! Overflows inside the tape. When the carry reaches a `1001` followed by `000` or by `010 1000` (left by a merger of
two walls), the head turns back in the overflow loop instead of bouncing, exactly as at the final `1001`. -/

theorem ob_000 (L R : Tape) : steps 26 ⟨L, app [false, false, false, true, false, false, true, false, false, false] R, .D⟩ =
    some ⟨app [false, true] L, app [true, false, false, false, true, false, false, true] R, .D⟩ := rfl
theorem ob_010 (L R : Tape) :
    steps 44 ⟨L, app [false, false, false, true, false, false, true, false, true, false, true, false, false, false] R, .D⟩ =
    some ⟨app [false, true] L, app [true, false, false, false, true, false, false, false, true, false, false, true] R, .D⟩ := rfl

/-- **An overflow at any wall** after which the head turns back in the overflow loop (`hb`). -/
theorem sweep_overflow_at {u u' : List Bool}
    (hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [false, true] L, app (true :: u') R, .D⟩)
    (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app u R)), .D⟩
      ⟨blank, app [true, false, false, true] (rep (x + 1) c (CHO gs (app (true :: u') R))), .D⟩ := by
  have h1 := right_start x (CH w3 gs (app u R))
  have h2 := right_pass x (app u R) gs []
  rw [List.append_nil] at h2
  have h3 := hb (LT gs.reverse x) R
  have h4 := o_ret x gs.reverse (app u' R)
  have e : app [true, false, false, true, true] (app cp (rep x cp (VO gs.reverse (app u' R)))) =
      app [true, false, false, true] (rep (x + 1) c (CHO gs (app (true :: u') R))) := by
    show app [true, false, false, true] (app [true] (rep (x + 1) cp _)) = _
    rw [rot_1, vo_read]; rfl
  rw [e] at h4
  exact h1.tr (h2.tr (h3.tr h4))

/-- The overflow at `1001 000`: `(1000)^(x+1) (10011 (1000)^gᵢ)… 1001 000 R` becomes
`1001 (1000)^(x+1) (1000 0 (1000)^gᵢ)… 1000 1001 R`. -/
theorem sweep_overflow_000 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, false, false] R)), .D⟩
      ⟨blank, app [true, false, false, true] (rep (x + 1) c (CHO gs (app [true, false, false, false, true, false, false, true] R))), .D⟩ :=
  sweep_overflow_at (fun L R => .of (ob_000 L R)) x gs R

/-- The overflow at `1001 010 1000`. -/
theorem sweep_overflow_010 (x : Nat) (gs : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, true, false, false, false] R)), .D⟩
      ⟨blank, app [true, false, false, true] (rep (x + 1) c
        (CHO gs (app [true, false, false, false, true, false, false, false, true, false, false, true] R))), .D⟩ :=
  sweep_overflow_at (fun L R => .of (ob_010 L R)) x gs R

/-- The sweep after an overflow, when the tape starts with the new wall `1001` and no block before it. -/
theorem s_hat (R : Tape) : steps 43 ⟨blank, app [true, false, false, true, true, false, false, false] R, .D⟩ =
    some ⟨blank, app [true, false, false, false, true, false, false, true, true, false, false] R, .D⟩ := rfl

end H144992

#print axioms H144992.sweep
#print axioms H144992.sweep_z
#print axioms H144992.sweep_m0
#print axioms H144992.sweep_overflow
#print axioms H144992.sweep_overflow_at

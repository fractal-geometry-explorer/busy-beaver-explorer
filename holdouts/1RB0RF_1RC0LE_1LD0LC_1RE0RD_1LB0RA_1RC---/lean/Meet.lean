import Copy
import Walls

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: copying fronts keep their distance, and what a front makes of a single `101`

Written by hand, on top of `Copy.lean` and `Walls.lean`.

* `keep_distance`: two copying fronts in one tape never meet.  While the outer one takes the letters `p`, the inner one gives
  out letters `q` that cost the same number of trips (two for a `u`, three for a `v`), so the text between them keeps its cost.
* `meeting`: a front `0 u` that has only letters `u` between itself and a single `101` with a `u` behind it turns the `101` into two
  letters `v` and one more front: `0 u u^(i+2) 101 u` becomes `v v u^i 0 u 0 u`, for every `i` and any rest that sends the
  head back twice.  Letters `v` that were in no text before are made here.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382.Copy

open TM

set_option maxRecDepth 20000

/-- `k` trips into the rest in a row: each time the head is sent back with a new header. -/
inductive Trips : Nat → Tape → Tape → Prop
  | zero {y : Tape} : Trips 0 y y
  | succ {k n : Nat} {y y1 y2 : Tape} (h : Ret n y y1) (t : Trips k y1 y2) : Trips (k + 1) y y2

theorem Trips.trans {a b : Nat} {x y z : Tape} (h : Trips a x y) (h' : Trips b y z) : Trips (b + a) x z := by
  induction h with
  | zero => exact h'
  | succ r _ ih => exact .succ r (ih h')

theorem Trips.split {a b : Nat} {x z : Tape} (h : Trips (b + a) x z) : ∃ y, Trips a x y ∧ Trips b y z := by
  induction a generalizing x with
  | zero => exact ⟨x, .zero, h⟩
  | succ a ih =>
    match h with
    | .succ r t =>
      obtain ⟨y, h1, h2⟩ := ih t
      exact ⟨y, .succ r h1, h2⟩

/-- Letters in front of the rest let the trips through. -/
theorem Trips.through {k : Nat} {x y : Tape} (h : Trips k x y) (w : List Bool) : Trips k (zone w x) (zone w y) := by
  induction h with
  | zero => exact .zero
  | succ r _ ih => exact .succ (Copy.through r w) ih

/-- Trips to the inner edge of the zone are visits to the end of the tape. -/
theorem Trips.visits {k : Nat} {x y : Tape} (h : Trips k x y) (w : List Bool) : ∃ m, steps m (atEnd w x) = some (atEnd w y) := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | succ r _ ih =>
    obtain ⟨m, h2⟩ := ih
    exact ⟨_, steps_seq H112382.trans (zone_visit r w) h2⟩

/-- The front `g` moves a letter to its outer side, and lets exactly as many trips through as come in. -/
def Transit (g : Tape → Tape) : Prop :=
  ∀ (a : Bool) (y y' : Tape), Trips (cost [a]) y y' → Trips (cost [a]) (g (zone [a] y)) (zone [a] (g y'))

theorem frontA_transit : Transit frontA := by
  intro a y y' h
  cases a
  · match h with
    | .succ h0 (.succ h1 .zero) => exact .succ (frontA_u_1) (.succ (frontA_u_2 h0 h1) .zero)
  · match h with
    | .succ h0 (.succ h1 (.succ h2 .zero)) => exact .succ (frontA_v_1) (.succ (frontA_v_2 h0 h1) (.succ (frontA_v_3 h2) .zero))

theorem frontB_transit : Transit frontB := by
  intro a y y' h
  cases a
  · match h with
    | .succ h0 (.succ h1 .zero) => exact .succ (frontB_u_1) (.succ (frontB_u_2 h0 h1) .zero)
  · match h with
    | .succ h0 (.succ h1 (.succ h2 .zero)) => exact .succ (frontB_v_1) (.succ (frontB_v_2 h0 h1) (.succ (frontB_v_3 h2) .zero))

theorem frontC_transit : Transit frontC := by
  intro a y y' h
  cases a
  · match h with
    | .succ h0 (.succ h1 .zero) => exact .succ (frontC_u_1) (.succ (frontC_u_2 h0 h1) .zero)
  · match h with
    | .succ h0 (.succ h1 (.succ h2 .zero)) => exact .succ (frontC_v_1) (.succ (frontC_v_2 h0 h1 h2) (.succ (frontC_v_3) .zero))

theorem frontD_transit : Transit frontD := by
  intro a y y' h
  cases a
  · match h with
    | .succ h0 (.succ h1 .zero) => exact .succ (frontD_u_1) (.succ (frontD_u_2 h0 h1) .zero)
  · match h with
    | .succ h0 (.succ h1 (.succ h2 .zero)) => exact .succ (frontD_v_1) (.succ (frontD_v_2 h0 h1 h2) (.succ (frontD_v_3) .zero))

theorem frontE_transit : Transit frontE := by
  intro a y y' h
  cases a
  · match h with
    | .succ h0 (.succ h1 .zero) => exact .succ (frontE_u_1) (.succ (frontE_u_2 h0 h1) .zero)
  · match h with
    | .succ h0 (.succ h1 (.succ h2 .zero)) => exact .succ (frontE_v_1) (.succ (frontE_v_2 h0 h1 h2) (.succ (frontE_v_3) .zero))

/-- A text of any length moves through the front. -/
theorem text_through {g : Tape → Tape} (hg : Transit g) (t : List Bool) {y y' : Tape} (h : Trips (cost t) y y') :
    Trips (cost t) (g (zone t y)) (zone t (g y')) := by
  induction t generalizing y with
  | nil => cases h; exact .zero
  | cons a t ih =>
    rw [cost_cons] at h ⊢
    obtain ⟨x, h1, h2⟩ := h.split
    exact (hg a _ _ (h1.through t)).trans ((ih h2).through [a])

theorem cost_append (p q : List Bool) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons a p ih => rw [List.cons_append, cost_cons, cost_cons a p, ih]; omega

/-- **Copying fronts keep their distance.**  The text between them changes from `p ++ m` to `m ++ q`; its cost stays the same
(`distance`). -/
theorem keep_distance {g g' : Tape → Tape} (hg : Transit g) (hg' : Transit g') (p m q : List Bool)
    (e : cost p = cost q) {y y' : Tape} (h : Trips (cost q) y y') :
    Trips (cost p) (g (zone (p ++ m) (g' (zone q y)))) (zone p (g (zone (m ++ q) (g' y')))) := by
  rw [zone_append, zone_append]
  exact text_through hg p (e ▸ (text_through hg' q h).through m)

theorem distance (p m q : List Bool) (e : cost p = cost q) : cost (p ++ m) = cost (m ++ q) := by
  rw [cost_append, cost_append]; omega

/-! ## The meeting of a front with a single `101` -/

/-- `u^n`. -/
def us (n : Nat) : List Bool := List.replicate n false

theorem zone_us (n : Nat) (y : Tape) : zone (us n) y = rep n [true, false, true, true, false, false] y := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (app (letIn false)) ih

theorem crossed_us (n : Nat) (X : Tape) : crossed (us n) X = rep n [false, true, false, true, false, true] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact (ih _).trans (rep_app_comm n _ X)

/-- `101 u` is written as a wall, and the head runs on inward through `u^n`. -/
theorem wall_us (n : Nat) (X R : Tape) :
    steps (95 + 84 * n) (at_ (app foot X) (app [true, false, true] (app (letIn false) (zone (us n) R)))) =
      some (at_ (app foot (rep n [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X))) R) := by
  have h1 : steps 95 (at_ (app foot X) (app [true, false, true] (app (letIn false) (zone (us n) R)))) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X)))
        (zone (us n) R)) := rfl
  obtain ⟨k, hk, h2⟩ := inward (us n) (app [true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X)) R
  rw [recut, crossed_us] at h2
  have c1 : (us n).count true = 0 := by simp [us, List.count_replicate]
  have c2 : (us n).count false = n := by simp [us]
  have c3 : (us n).length = n := by simp [us]
  rw [c1, c2, c3] at hk
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-- The way back out through `u^n`, with the header `1110010`: every letter is written as `010110`. -/
theorem back_us (n : Nat) (X R : Tape) :
    steps (18 * n) (at_ (rep n [false, true, false, true, false, true] X) (app [true, true, true, false, false, true, false] (cons false R))) =
      some (at_ X (app [true, true, true, false, false, true, false] (cons false (rep n [true, false, true, true, false, false] R)))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : steps 18 (at_ (rep (n + 1) [false, true, false, true, false, true] X) (app [true, true, true, false, false, true, false] (cons false R))) =
        some (at_ (rep n [false, true, false, true, false, true] X) (app [true, true, true, false, false, true, false] (cons false (app [true, false, true, true, false, false] R)))) := rfl
    have h2 := ih (app [true, false, true, true, false, false] R)
    rw [rep_app_comm] at h2
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-- The trip on which the `101` in front of `u^(i+1)` and the single `101` behind it are used up. -/
theorem meet_trip (i : Nat) {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (527 + 102 * i + n0 + n1) (app [true, false, true] (zone (us (i + 2)) (app [true, false, true] (zone [false] y))))
      (zone [true] (zone (us i) (frontB y2))) := by
  intro X
  have a1 := wall_us (i + 1) X (app [true, false, true] (zone [false] y))
  have a2 := wall_us 0 (rep (i + 1) [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X)) y
  have a3 := wall_visit [] (app [true, false, true] (rep (i + 1) [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X))) y1
  have e : rep (i + 1) [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X) =
      app [false, true, false, true, false, true, false, true] (rep i [false, true, false, true, false, true] (app [false, false, true, false, true, false, true] X)) := by
    have := rep_rotate (i + 1) [false, true] [false, true, false, true, false, true] [false, true, false, true, false, true] rfl (app [false, false, true, false, true, false, true] X)
    exact this.symm
  have a4 : steps 34 (at_ (app [true, false, true] (app [true, false, true] (rep (i + 1) [false, true, false, true, false, true] (app [false, true, false, false, true, false, true, false, true] X)))) (app hdr y2)) =
      some (at_ (rep i [false, true, false, true, false, true] (app [false, false, true, false, true, false, true] X)) (app [true, true, true, false, false, true, false] (cons false (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false] y2)))) := by
    rw [e]; rfl
  have a5 := back_us i (app [false, false, true, false, true, false, true] X) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false] y2)
  have a6 : ∀ R : Tape, steps 71 (at_ (app [false, false, true, false, true, false, true] X) (app [true, true, true, false, false, true, false] (cons false R))) =
      some (at_ X (app hdr (zone [true] R))) := fun _ => rfl
  have a7 := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
    (steps_seq trans a1 a2) (h0 _)) a3) (h1 _)) a4) a5) (a6 _)
  rw [zone_us i]
  exact steps_congr trans (by simp; omega) a7

/-- **The meeting.**  Two trips: `0 u u^(i+2) 101 u y` becomes `v v u^i 0 u 0 u y2`. -/
theorem meeting (i : Nat) {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Trips 2 (frontA (zone (us (i + 2)) (app [true, false, true] (zone [false] y))))
      (zone [true, true] (zone (us i) (frontB y2))) :=
  .succ (birth _) (.succ (through (meet_trip i h0 h1) [true]) .zero)

end H112382.Copy

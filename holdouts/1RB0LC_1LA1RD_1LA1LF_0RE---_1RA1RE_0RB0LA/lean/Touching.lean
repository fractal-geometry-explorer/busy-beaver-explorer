import Meetings

/-!
# Walls that touch

Several walls in a row: first any number of walls `ahead (w+1)`, then any number of walls `010110`, then a token.  One visit
to all of them, with anything to their right.

* `Front R V`: what the tape `R` right behind a wall that is ahead makes of itself.  It is the only thing the wall in front
  has to know: `trip_ahead` for a visit, `front_ahead` for a further wall in front.
* `front_take`, `front_empty`: `R` begins with `m` walls and a token that is not empty, or empty.
* `trip_walls`: a visit to `m + 1` walls in a row.
* `trip_ahead_zero`, `front_ahead_zero`: with `ahead 0` in front of the `m` walls, if the token is not empty.
* `row_take`, `row_empty`: one visit to a whole row.
* `Fronts m Z V`: `Front` done `m` times.  Each of `m` walls in a row does it once.
-/

namespace H124153

open TM

/-- The head enters `R` from a wall that is ahead, behind `0101`; it comes back and leaves `1010 V`. -/
def Front (R V : Tape) : Prop :=
  ∃ n, ∀ L : Tape, steps n ⟨app [true, false, true, false] L, R, .A⟩ = some (lcfg L (app [true, false, true, false] V) .A)

inductive Fronts : Nat → Tape → Tape → Prop
  | zero (Z : Tape) : Fronts 0 Z Z
  | succ {m : Nat} {Z Z' V : Tape} : Front Z Z' → Fronts m Z' V → Fronts (m + 1) Z V

/-! ## Moves of the head -/

theorem pairs_right (k : Nat) : ∀ L R : Tape, steps (k * 6) ⟨app [true, false] L, rep k [true, false] R, .A⟩
    = some ⟨app [true, false] (rep k [true, false] L), R, .A⟩ := by
  have c : ∀ L R : Tape, steps 6 ⟨app [true, false] L, app [true, false] R, .A⟩
      = some ⟨app [true, false] (app [true, false] L), R, .A⟩ := fun _ _ => rfl
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have h := steps_seq trans (c L (rep k [true, false] R)) (ih _ R)
    rw [rep_app_comm] at h
    exact steps_congr trans (by omega) h

/-- The head carrying `0100` through pairs. -/
theorem carried (k : Nat) (L R : Tape) : steps (k * 6 + 4) ⟨L, app [false, true, false, false] (rep k [true, false] R), .F⟩
    = some ⟨app [true, false, true, false] (rep k [true, false] L), R, .A⟩ :=
  steps_seq trans (carry k L R) (show steps 4 _ = _ from rfl)

/-- The cells left of the head behind walls in a row (nearest first), but for the last cells `1110`. -/
def passed (m : Nat) (L : Tape) : Tape := rep m [true, true, true, true, true, false] L

theorem walls_right (m : Nat) : ∀ L R : Tape, steps (m * 6) ⟨app [true, true, true, false] L, rep m wall R, .A⟩
    = some ⟨app [true, true, true, false] (passed m L), R, .A⟩ := by
  have c : ∀ L R : Tape, steps 6 ⟨app [true, true, true, false] L, app wall R, .A⟩
      = some ⟨app [true, true, true, false] (app [true, true, true, true, true, false] L), R, .A⟩ := fun _ _ => rfl
  induction m with
  | zero => intro L R; rfl
  | succ m ih =>
    intro L R
    have h := steps_seq trans (c L (rep m wall R)) (ih _ R)
    rw [passed, rep_app_comm] at h
    exact steps_congr trans (by omega) h

/-- What stands to the right of the head when `010101` behind walls has turned it back. -/
def turned (m : Nat) (R : Tape) : Tape := rep m [false, true, true, false, false, true] (app [false, true, true, false] R)

theorem turn (L R : Tape) : steps 19 ⟨app [true, true, true, false] L, app w6 R, .A⟩ = some (lcfg L (turned 1 R) .C) := rfl

theorem turned_left (m : Nat) : ∀ (k : Nat) (L R : Tape),
    steps (m * 8) (lcfg (passed m L) (turned (k + 1) R) .C) = some (lcfg L (turned (k + 1 + m) R) .C) := by
  have c : ∀ (k : Nat) (L R : Tape), steps 8 (lcfg (app [true, true, true, true, true, false] L) (turned (k + 1) R) .C)
      = some (lcfg L (turned (k + 2) R) .C) := fun _ _ _ => rfl
  induction m with
  | zero => intro k L R; rfl
  | succ m ih =>
    intro k L R
    have h := steps_seq trans (c k (passed m L) R) (ih (k + 1) L R)
    rw [show k + 1 + 1 + m = k + 1 + (m + 1) by omega] at h
    exact steps_congr trans (by omega) h

theorem turned_right (m : Nat) : ∀ L R : Tape, steps (m * 6 + 4) ⟨L, turned m R, .D⟩
    = some ⟨app [true, true, true, false] (passed m L), R, .A⟩ := by
  have c : ∀ L R : Tape, steps 6 ⟨L, app [false, true, true, false, false, true] R, .D⟩
      = some ⟨app [true, true, true, true, true, false] L, R, .D⟩ := fun _ _ => rfl
  induction m with
  | zero => intro L R; rfl
  | succ m ih =>
    intro L R
    have h := steps_seq trans (c L (turned m R)) (ih _ R)
    rw [passed, rep_app_comm] at h
    exact steps_congr trans (by omega) h

theorem turned_walls (m : Nat) (R : Tape) : app [false, true] (turned (m + 1) R) = rep (m + 2) wall R := by
  have h := rep_rotate (m + 1) [false, true] [false, true, true, false, false, true] wall rfl (app [false, true, true, false] R)
  rw [turned, h, show app [false, true] (app [false, true, true, false] R) = app wall R from rfl, rep_app_comm]

/-! ## Walls in a row -/

/-- Behind walls in a row the head pushes them over a piece `010101`. -/
theorem push (m : Nat) (L R : Tape) :
    steps (19 + m * 8 + 23 + (m * 6 + 4)) ⟨app [true, true, true, false] (passed m (app [true, true, true, true, false] L)), app w6 R, .A⟩
      = some ⟨app [true, true, true, false] (passed m (app [true, true, true, true, false] (app [true, false, true, false, true, false] L))), R, .A⟩ := by
  have h := turned_left m 0 (app [true, true, true, true, false] L) R
  rw [show 0 + 1 + m = m + 1 by omega] at h
  have c : steps 23 (lcfg (app [true, true, true, true, false] L) (turned (m + 1) R) .C)
      = some ⟨app [true, true, true, true, false] (app [true, false, true, false, true, false] L), turned m R, .D⟩ := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (turn _ R) h) c) (turned_right m _ R)

/-- The way to the right over `m + 1` walls and a token. -/
theorem walls_token (m x : Nat) (R : Tape) : ∃ n, ∀ L : Tape,
    steps n ⟨app [true, true, true, false] (passed m (app [true, true, true, true, false] L)), app (tk x) R, .A⟩
      = some ⟨app [true, true, false] (passed (m + 1) (app [true, true, true, true, false] (rep (3 * x) [true, false] L))), R, .A⟩ := by
  induction x with
  | zero => exact ⟨5, fun L => rfl⟩
  | succ x ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨19 + m * 8 + 23 + (m * 6 + 4) + n, fun L => ?_⟩
    have e : app (tk (x + 1)) R = app w6 (app (tk x) R) := by simp only [tk, pw, List.append_assoc, app_app]
    have e' : rep (3 * x) [true, false] (app [true, false, true, false, true, false] L) = rep (3 * (x + 1)) [true, false] L := by
      rw [show 3 * (x + 1) = 3 * x + 3 by omega, rep_add]; rfl
    have h' := h (app [true, false, true, false, true, false] L)
    rw [e'] at h'
    rw [e]
    exact steps_seq trans (push m L _) h'

/-- The way back: each wall sends the head once more into the rest. -/
theorem walls_back {m : Nat} {Z V : Tape} (h : Fronts m Z V) : ∀ z, ∃ n, ∀ L : Tape,
    steps n (lcfg (passed m L) (rep (3 * z + 1) [true, false] Z) .A)
      = some (lcfg L (rep (3 * (z + m) + 1) [true, false] V) .A) := by
  induction h with
  | zero Z => intro z; exact ⟨0, fun L => rfl⟩
  | @succ m Z Z' V h _ ih =>
    intro z
    obtain ⟨n, h⟩ := h
    obtain ⟨n', h'⟩ := ih (z + 1)
    refine ⟨5 + ((3 * z + 2) * 6 + 4) + n + (3 * z + 2) * 2 + n', fun L => ?_⟩
    have s1 : steps 5 (lcfg (passed (m + 1) L) (rep (3 * z + 1) [true, false] Z) .A)
        = some ⟨passed m L, app [false, true, false, false] (rep (3 * z + 2) [true, false] Z), .F⟩ := rfl
    have s := steps_seq trans (steps_seq trans (steps_seq trans s1 (carried (3 * z + 2) _ Z)) (h _)) (left_pairs (3 * z + 2) _ _)
    have e : rep (3 * z + 2) [true, false] (app [true, false, true, false] Z') = rep (3 * (z + 1) + 1) [true, false] Z' := by
      rw [show 3 * (z + 1) + 1 = (3 * z + 2) + 2 by omega, rep_add (3 * z + 2) 2]; rfl
    rw [e] at s
    have s' := h' L
    rw [show z + 1 + m = z + (m + 1) by omega] at s'
    exact steps_seq trans s s'

theorem app_inj {Q Q' : Tape} (h : app [false, true, false] Q = app [false, true, false] Q') : Q = Q' :=
  congrArg (fun T => tail (tail (tail T))) h

theorem token_cells (z : Nat) (Z : Tape) : app (tk z) Z = app [false, true, false] (rep (3 * z + 1) [true, false] Z) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    have e : app (tk (z + 1)) Z = app w6 (app (tk z) Z) := by simp only [tk, pw, List.append_assoc, app_app]
    rw [e, ih, show 3 * (z + 1) + 1 = 3 + (3 * z + 1) by omega, rep_add 3]; rfl

/-- What a visit leaves in the raw form, if it is a token `z` and `Z`. -/
theorem Next.raw {R Z : Tape} {z : Nat} (h : Next R (app (tk z) Z)) : Visit R (rep (3 * z + 1) [true, false] Z) := by
  obtain ⟨Q, h, e⟩ := h
  rw [token_cells] at e
  rwa [app_inj e]

/-- **A visit to `m + 1` walls in a row**, a token `x` and `R`. -/
theorem trip_walls (m x z : Nat) {R Z V : Tape} (h : Next R (app (tk z) Z)) (h' : Fronts (m + 1) Z V) :
    Next (rep (m + 1) wall (app (tk x) R)) (app (tk x) (app (tk (z + (m + 1))) V)) := by
  obtain ⟨n, h⟩ := h.raw
  obtain ⟨n1, h1⟩ := walls_token m x R
  obtain ⟨n2, h2⟩ := walls_back h' z
  refine ⟨rep (3 * x + 1) [true, false] (app (tk (z + (m + 1))) V), ⟨6 + m * 6 + n1 + n + n2 + (3 + (3 * x + 1) * 2), fun L => ?_⟩, ?_⟩
  · have s0 : steps 6 ⟨app [true, true, false] L, rep (m + 1) wall (app (tk x) R), .A⟩
        = some ⟨app [true, true, true, false] (app [true, true, true, true, false] L), rep m wall (app (tk x) R), .A⟩ := rfl
    rw [token_cells (z + (m + 1))]
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 (walls_right m _ _)) (h1 L)) (h _))
      (h2 _)) (last_pairs x L _)
  · exact token_cells x _

/-! ## `Front` -/

/-- Walls and a token that is not empty: there is one wall more, and the rest is not visited. -/
theorem front_take (m u : Nat) (R : Tape) : Front (rep m wall (app (tk (u + 1)) R)) (rep (m + 1) wall (app (tk u) R)) := by
  have e : app (tk (u + 1)) R = app w6 (app (tk u) R) := by simp only [tk, pw, List.append_assoc, app_app]
  rw [e]
  cases m with
  | zero => exact ⟨17, fun L => rfl⟩
  | succ m =>
    refine ⟨6 + m * 6 + 19 + m * 8 + 6, fun L => ?_⟩
    have s0 : steps 6 ⟨app [true, false, true, false] L, rep (m + 1) wall (app w6 (app (tk u) R)), .A⟩
        = some ⟨app [true, true, true, false] (app [true, true, true, false, true, false] L), rep m wall (app w6 (app (tk u) R)), .A⟩ := rfl
    have h := turned_left m 0 (app [true, true, true, false, true, false] L) (app (tk u) R)
    rw [show 0 + 1 + m = m + 1 by omega] at h
    have s1 : steps 6 (lcfg (app [true, true, true, false, true, false] L) (turned (m + 1) (app (tk u) R)) .C)
        = some (lcfg L (app [true, false, true, false] (app [false, true] (turned (m + 1) (app (tk u) R)))) .A) := rfl
    rw [turned_walls] at s1
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 (walls_right m _ _)) (turn _ _)) h) s1

/-- The way back at the end of `Front`. -/
theorem front_back (z : Nat) (L V : Tape) : steps 20 (lcfg (app [true, true, true, false, true, false] L) (rep (3 * z + 1) [true, false] V) .A)
    = some (lcfg L (app [true, false, true, false] (ahead z V)) .A) := rfl

/-- `m` walls and an empty token: the rest gets a visit, and the first wall is ahead. -/
theorem front_empty (m z : Nat) {R Z V : Tape} (h : Next R (app (tk z) Z)) (h' : Fronts m Z V) :
    Front (rep m wall (app (tk 0) R)) (ahead (z + m) V) := by
  obtain ⟨n, h⟩ := h.raw
  obtain ⟨n2, h2⟩ := walls_back h' z
  refine ⟨m * 6 + 5 + n + n2 + 20, fun L => ?_⟩
  have s : steps (m * 6 + 5) ⟨app [true, false, true, false] L, rep m wall (app (tk 0) R), .A⟩
      = some ⟨app [true, true, false] (passed m (app [true, true, true, false, true, false] L)), R, .A⟩ := by
    cases m with
    | zero => rfl
    | succ m =>
      have s0 : steps 6 ⟨app [true, false, true, false] L, rep (m + 1) wall (app (tk 0) R), .A⟩
          = some ⟨app [true, true, true, false] (app [true, true, true, false, true, false] L), rep m wall (app (tk 0) R), .A⟩ := rfl
      have s1 : ∀ Y : Tape, steps 5 ⟨app [true, true, true, false] Y, app (tk 0) R, .A⟩
          = some ⟨app [true, true, false] (app [true, true, true, true, true, false] Y), R, .A⟩ := fun _ => rfl
      exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans s0 (walls_right m _ _)) (s1 _))
  exact steps_seq trans (steps_seq trans (steps_seq trans s (h _)) (h2 _)) (front_back (z + m) L V)

/-- A wall that is ahead, in front of `R`. -/
theorem front_ahead (w : Nat) {R V : Tape} (h : Front R V) : Front (ahead (w + 1) R) (ahead (w + 1) V) := by
  obtain ⟨n, h⟩ := h
  refine ⟨4 + (3 * (w + 1)) * 6 + n + (3 * w + 2) * 2 + 20, fun L => ?_⟩
  have s0 : steps 4 ⟨app [true, false, true, false] L, ahead (w + 1) R, .A⟩
      = some ⟨app [true, false] (app [true, true, true, false, true, false] L), rep (3 * (w + 1)) [true, false] R, .A⟩ := rfl
  have e : app [true, false] (rep (3 * (w + 1)) [true, false] (app [true, true, true, false, true, false] L))
      = app [true, false, true, false] (rep (3 * w + 2) [true, false] (app [true, true, true, false, true, false] L)) := rfl
  have s1 := pairs_right (3 * (w + 1)) (app [true, true, true, false, true, false] L) R
  rw [e] at s1
  have s2 := left_pairs (3 * w + 2) (app [true, true, true, false, true, false] L) (app [true, false, true, false] V)
  have s3 : steps 20 (lcfg (app [true, true, true, false, true, false] L) (rep (3 * w + 2) [true, false] (app [true, false, true, false] V)) .A)
      = some (lcfg L (app [true, false, true, false] (ahead (w + 1) V)) .A) := by
    have e : rep (3 * w + 2) [true, false] (app [true, false, true, false] V) = rep (3 * (w + 1) + 1) [true, false] V := by
      rw [show 3 * (w + 1) + 1 = (3 * w + 2) + 2 by omega, rep_add (3 * w + 2) 2]; rfl
    rw [e]
    exact front_back (w + 1) L V
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 s1) (h _)) s2) s3

/-- **A visit to a wall that is ahead**, with any `R` behind it. -/
theorem trip_ahead (w : Nat) {R V : Tape} (h : Front R V) : Next (ahead (w + 1) R) (app (tT [0, w + 1]) V) := by
  obtain ⟨n, h⟩ := h
  refine ⟨rep 1 [true, false] (app [false, true, false] (rep (3 * w + 2) [true, false] (app [true, false, true, false] V))),
    ⟨4 + (3 * (w + 1)) * 6 + n + (3 * w + 2) * 2 + (3 + (3 * 0 + 1) * 2), fun L => ?_⟩, ?_⟩
  · have s0 : steps 4 ⟨app [true, true, false] L, ahead (w + 1) R, .A⟩
        = some ⟨app [true, false] (app [true, true, true, true, false] L), rep (3 * (w + 1)) [true, false] R, .A⟩ := rfl
    have e : app [true, false] (rep (3 * (w + 1)) [true, false] (app [true, true, true, true, false] L))
        = app [true, false, true, false] (rep (3 * w + 2) [true, false] (app [true, true, true, true, false] L)) := rfl
    have s1 := pairs_right (3 * (w + 1)) (app [true, true, true, true, false] L) R
    rw [e] at s1
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 s1) (h _)) (left_pairs (3 * w + 2) _ _))
      (last_pairs 0 L _)
  · simp only [tT, List.append_nil, ← app_app]
    rw [token_cells (w + 1), show 3 * (w + 1) + 1 = (3 * w + 2) + 2 by omega, rep_add (3 * w + 2) 2]
    rfl

/-! ## `ahead 0`, if there is something to take -/

theorem trip_ahead_zero (m u : Nat) (R : Tape) :
    Next (ahead 0 (rep m wall (app (tk (u + 1)) R))) (app (tT [0, 0]) (rep (m + 1) wall (app (tk u) R))) := by
  have e : app (tk (u + 1)) R = app w6 (app (tk u) R) := by simp only [tk, pw, List.append_assoc, app_app]
  rw [e]
  refine ⟨app [true, false, false, true, false, true, false] (rep (m + 1) wall (app (tk u) R)), ?_, rfl⟩
  cases m with
  | zero => exact ⟨24, fun L => rfl⟩
  | succ m =>
    refine ⟨10 + m * 6 + 19 + m * 8 + 9, fun L => ?_⟩
    have s0 : steps 10 ⟨app [true, true, false] L, ahead 0 (rep (m + 1) wall (app w6 (app (tk u) R))), .A⟩
        = some ⟨app [true, true, true, false] (app [true, true, true, false, true, true, true, true, false] L),
          rep m wall (app w6 (app (tk u) R)), .A⟩ := rfl
    have h := turned_left m 0 (app [true, true, true, false, true, true, true, true, false] L) (app (tk u) R)
    rw [show 0 + 1 + m = m + 1 by omega] at h
    have s1 : steps 9 (lcfg (app [true, true, true, false, true, true, true, true, false] L) (turned (m + 1) (app (tk u) R)) .C)
        = some (lcfg L (app [true, false, false, true, false, true, false] (app [false, true] (turned (m + 1) (app (tk u) R)))) .A) := rfl
    rw [turned_walls] at s1
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 (walls_right m _ _)) (turn _ _)) h) s1

theorem front_ahead_zero (m u : Nat) (R : Tape) :
    Front (ahead 0 (rep m wall (app (tk (u + 1)) R))) (ahead 0 (rep (m + 1) wall (app (tk u) R))) := by
  have e : app (tk (u + 1)) R = app w6 (app (tk u) R) := by simp only [tk, pw, List.append_assoc, app_app]
  rw [e]
  cases m with
  | zero => exact ⟨39, fun L => rfl⟩
  | succ m =>
    refine ⟨10 + m * 6 + 19 + m * 8 + 24, fun L => ?_⟩
    have s0 : steps 10 ⟨app [true, false, true, false] L, ahead 0 (rep (m + 1) wall (app w6 (app (tk u) R))), .A⟩
        = some ⟨app [true, true, true, false] (app [true, true, true, false, true, true, true, false, true, false] L),
          rep m wall (app w6 (app (tk u) R)), .A⟩ := rfl
    have h := turned_left m 0 (app [true, true, true, false, true, true, true, false, true, false] L) (app (tk u) R)
    rw [show 0 + 1 + m = m + 1 by omega] at h
    have s1 : steps 24 (lcfg (app [true, true, true, false, true, true, true, false, true, false] L) (turned (m + 1) (app (tk u) R)) .C)
        = some (lcfg L (app [true, false, true, false, false, true, false, false] (app [false, true] (turned (m + 1) (app (tk u) R)))) .A) := rfl
    rw [turned_walls] at s1
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 (walls_right m _ _)) (turn _ _)) h) s1

/-! ## A whole row -/

/-- Walls that are ahead, with `w + 1` for each `w` of the list, in front of `R`. -/
def aheads : List Nat → Tape → Tape
  | [], R => R
  | w :: ws, R => ahead (w + 1) (aheads ws R)

theorem front_aheads (ws : List Nat) {R V : Tape} (h : Front R V) : Front (aheads ws R) (aheads ws V) := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact front_ahead w ih

/-- **Touching walls in front of a token that is not empty**, any number of either kind: the first wall leaves `0 w+1` behind
and is gone, a new one stands in front of the token, and the rest `R` is not visited. -/
theorem row_take (w : Nat) (ws : List Nat) (m u : Nat) (R : Tape) :
    Next (aheads (w :: ws) (rep m wall (app (tk (u + 1)) R)))
      (app (tT [0, w + 1]) (aheads ws (rep (m + 1) wall (app (tk u) R)))) :=
  trip_ahead w (front_aheads ws (front_take m u R))

/-- **Touching walls in front of an empty token**: the rest gets its visit, the `m` walls act on it one after the other, and
they and the token become one wall that is ahead. -/
theorem row_empty (w : Nat) (ws : List Nat) (m z : Nat) {R Z V : Tape} (h : Next R (app (tk z) Z)) (h' : Fronts m Z V) :
    Next (aheads (w :: ws) (rep m wall (app (tk 0) R))) (app (tT [0, w + 1]) (aheads ws (ahead (z + m) V))) :=
  trip_ahead w (front_aheads ws (front_empty m z h h'))

#print axioms trip_walls
#print axioms row_take
#print axioms row_empty
#print axioms trip_ahead_zero
#print axioms front_ahead_zero

end H124153

import BadMeetings
import Touching

/-!
# Every kind of wall, and a whole visit

Bad meetings make three more kinds of wall besides `wall` and `ahead w`:
`mirrored w` = `01011010 (10)^(3w)`, `wallH` = `010110110` and `wallJ w` = `010110 (01)^(3w) 0`.

When the head enters a row of tokens and walls, the cells just left of it are one of four words (`ctxs`).  There are only two
ways to come back.

* `Reg R y Z`: a visit turns `R` into the tokens `0 y` and `Z`.  Then what happens behind any of the four words follows.
* `Turn R F`: the head comes back early; it leaves `F`, and a wall in front of `R` can take this up.

`reg_...` and `turn_...` have one rule for each kind of wall, `next_...` a visit to a row that turns the head back.
`trip` computes one visit for any row of tokens and walls, and asks the rest behind it (`Ending`) only where these rules need
more of the tape; `trip_sound` is the proof.  In `unknown` the rest may be any tape; `Whole.lean` has the blank tape there.
-/

namespace H124153

open TM

/-- The head gets from `s` to `t`, whatever is on the left. -/
def Run (s t : Tape → Config) : Prop := ∃ n, ∀ L, steps n (s L) = some (t L)

theorem Run.trans {s t u : Tape → Config} : Run s t → Run t u → Run s u
  | ⟨n, h⟩, ⟨m, h'⟩ => ⟨n + m, fun L => steps_seq H124153.trans (h L) (h' L)⟩

theorem Run.on {s t : Tape → Config} (h : Run s t) (f : Tape → Tape) : Run (fun L => s (f L)) (fun L => t (f L)) :=
  h.imp fun _ h L => h (f L)

/-- What is left of the head at the edge of a token, behind a wall, behind a wall that is ahead, and behind `ahead 0`. -/
def cT : List Bool := [true, true, false]
def cU : List Bool := [true, true, true, false]
def cN : List Bool := [true, false, true, false]
def cZ : List Bool := [true, false, true, true]
def ctxs : List (List Bool) := [cT, cU, cN, cZ]

def pairs (k : Nat) (R : Tape) : Tape := rep k [true, false] R

structure Reg (R : Tape) (y : Nat) (Z : Tape) : Prop where
  t : Run (fun L => ⟨app cT L, R, .A⟩) (fun L => lcfg L (app [true, false, false, true, false, true, false] (pairs (3 * y) Z)) .A)
  u : Run (fun L => ⟨app cU L, R, .A⟩) (fun L => ⟨L, app [false, true, false, false, true, false, true, false] (pairs (3 * y) Z), .F⟩)
  n : Run (fun L => ⟨app cN L, R, .A⟩) (fun L => lcfg L (app cN (ahead y Z)) .A)
  z : Run (fun L => ⟨app cZ L, R, .A⟩) (fun L => ⟨app [true, true, true] L, app [false, true, false, true, false] (pairs (3 * y) Z), .B⟩)

structure Turn (R F : Tape) : Prop where
  u : Run (fun L => ⟨app cU L, R, .A⟩) (fun L => lcfg L (app [false, true, true, false] F) .C)
  n : Run (fun L => ⟨app cN L, R, .A⟩) (fun L => lcfg L (app cN F) .A)
  z : Run (fun L => ⟨app cZ L, R, .A⟩) (fun L => lcfg L (app cN F) .F)

/-! ## Rows that come back in the regular way -/

theorem Reg.front {R Z : Tape} {y : Nat} (h : Reg R y Z) : Front R (ahead y Z) := h.n

theorem Turn.front {R F : Tape} (h : Turn R F) : Front R F := h.n

/-- The head is back behind the first piece. -/
theorem reg_of_ret {R Z : Tape} {y : Nat}
    (h : ∀ c ∈ ctxs, Run (fun L => ⟨app c L, R, .A⟩) (fun L => lcfg (app [true, true] (app c L)) (app [true, false] (pairs (3 * y) Z)) .A)) :
    Reg R y Z where
  t := (h cT (by decide)).trans ⟨5, fun _ => rfl⟩
  u := (h cU (by decide)).trans ⟨5, fun _ => rfl⟩
  n := (h cN (by decide)).trans ⟨20, fun _ => rfl⟩
  z := (h cZ (by decide)).trans ⟨4, fun _ => rfl⟩

theorem all_ctxs {P : List Bool → Prop} (h1 : P cT) (h2 : P cU) (h3 : P cN) (h4 : P cZ) : ∀ c ∈ ctxs, P c := by
  intro c hc
  simp only [ctxs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

theorem reg_token {R Z : Tape} {y : Nat} (h : Next R (app (tk y) Z)) : Reg (app (tk 0) R) y Z := by
  obtain ⟨n, h⟩ := h.raw
  have e : rep (3 * y + 1) [true, false] Z = app [true, false] (pairs (3 * y) Z) := rfl
  rw [e] at h
  apply reg_of_ret
  apply all_ctxs <;> exact Run.trans ⟨5, fun _ => rfl⟩ ⟨n, fun L => h _⟩

theorem reg_ahead (w : Nat) {R V : Tape} (h : Front R V) : Reg (ahead (w + 1) R) (w + 1) V := by
  obtain ⟨n, h⟩ := h
  have e : ahead (w + 1) R = app [false, true, false, false] (rep (3 * (w + 1)) [true, false] R) := rfl
  have key : ∀ L : Tape, steps (3 * (w + 1) * 6 + n + (3 * w + 2) * 2)
      ⟨app [true, false] (app [true, true] L), rep (3 * (w + 1)) [true, false] R, .A⟩
        = some (lcfg (app [true, true] L) (app [true, false] (pairs (3 * (w + 1)) V)) .A) := by
    intro L
    have s1 := pairs_right (3 * (w + 1)) (app [true, true] L) R
    have e1 : app [true, false] (rep (3 * (w + 1)) [true, false] (app [true, true] L))
        = app [true, false, true, false] (rep (3 * w + 2) [true, false] (app [true, true] L)) := rfl
    rw [e1] at s1
    have s := steps_seq trans (steps_seq trans s1 (h _)) (left_pairs (3 * w + 2) _ _)
    have e2 : rep (3 * w + 2) [true, false] (app [true, false, true, false] V) = app [true, false] (pairs (3 * (w + 1)) V) := by
      show _ = rep (3 * (w + 1) + 1) [true, false] V
      rw [show 3 * (w + 1) + 1 = (3 * w + 2) + 2 by omega, rep_add (3 * w + 2) 2]; rfl
    rw [e2] at s
    exact s
  rw [e]
  apply reg_of_ret
  apply all_ctxs <;> exact Run.trans ⟨4, fun _ => rfl⟩ ⟨_, fun L => key _⟩

theorem reg_ahead_zero {R F : Tape} (h : Turn R F) : Reg (ahead 0 R) 0 F where
  t := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cT))).trans ⟨3, fun _ => rfl⟩
  u := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cU))).trans ⟨3, fun _ => rfl⟩
  n := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cN))).trans ⟨18, fun _ => rfl⟩
  z := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cZ))).trans ⟨2, fun _ => rfl⟩

theorem reg_mirrored (w : Nat) (R : Tape) : Reg (mirrored w R) 0 (ahead w R) :=
  ⟨⟨16, fun _ => rfl⟩, ⟨16, fun _ => rfl⟩, ⟨31, fun _ => rfl⟩, ⟨15, fun _ => rfl⟩⟩

def wallH : List Bool := [false, true, false, true, true, false, true, true, false]

theorem reg_H (R : Tape) : Reg (app wallH R) 0 (app (tk 0) R) :=
  ⟨⟨16, fun _ => rfl⟩, ⟨16, fun _ => rfl⟩, ⟨31, fun _ => rfl⟩, ⟨15, fun _ => rfl⟩⟩

/-- `U`, then `(01)^(3w)`, then `0`. -/
def wallJ (w : Nat) (R : Tape) : Tape := app wall (rep w w6 (app [false] R))

theorem reg_J (R : Tape) : Reg (wallJ 0 (app [false, true, false] R)) 0 (app wall R) :=
  ⟨⟨18, fun _ => rfl⟩, ⟨18, fun _ => rfl⟩, ⟨33, fun _ => rfl⟩, ⟨17, fun _ => rfl⟩⟩

theorem reg_wall {R Z V : Tape} {y : Nat} (h : Reg R y Z) (h' : Front Z V) : Reg (app wall R) (y + 1) V := by
  obtain ⟨n, h'⟩ := h'
  have key : Run (fun L => ⟨L, app [false, true, false, false, true, false, true, false] (pairs (3 * y) Z), .F⟩)
      (fun L => lcfg L (app [true, false] (pairs (3 * (y + 1)) V)) .A) := by
    refine ⟨((3 * y + 2) * 6 + 4) + n + (3 * y + 2) * 2, fun L => ?_⟩
    have s := steps_seq trans (steps_seq trans (carried (3 * y + 2) L Z) (h' _)) (left_pairs (3 * y + 2) _ _)
    have e2 : rep (3 * y + 2) [true, false] (app [true, false, true, false] V) = app [true, false] (pairs (3 * (y + 1)) V) := by
      show _ = rep (3 * (y + 1) + 1) [true, false] V
      rw [show 3 * (y + 1) + 1 = (3 * y + 2) + 2 by omega, rep_add (3 * y + 2) 2]; rfl
    rw [e2] at s
    exact s
  apply reg_of_ret
  apply all_ctxs
  · exact (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cT L)))).trans (key.on _)
  · exact (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cU L)))).trans (key.on _)
  · exact (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cN L)))).trans (key.on _)
  · exact (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cZ L)))).trans (key.on _)

/-! ## Rows that turn the head back -/

theorem turn_take (R : Tape) : Turn (app w6 R) (app wall R) := ⟨⟨19, fun _ => rfl⟩, ⟨17, fun _ => rfl⟩, ⟨17, fun _ => rfl⟩⟩

theorem turn_wall {R F : Tape} (h : Turn R F) : Turn (app wall R) (app wall F) where
  u := (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cU L)))).trans ⟨8, fun _ => rfl⟩
  n := (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cN L)))).trans ⟨6, fun _ => rfl⟩
  z := (Run.trans ⟨6, fun _ => rfl⟩ (h.u.on (fun L => app [true, true] (app cZ L)))).trans ⟨6, fun _ => rfl⟩

/-- A bad meeting. -/
theorem turn_crash {R V : Tape} {b : Nat} (h : Reg R b V) : Turn (ahead 0 R) (mirrored b V) where
  u := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cU))).trans ⟨10, fun _ => rfl⟩
  n := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cN))).trans ⟨8, fun _ => rfl⟩
  z := (Run.trans ⟨4, fun _ => rfl⟩ (h.z.on (app cZ))).trans ⟨8, fun _ => rfl⟩

/-! ## Visits to rows that turn the head back -/

/-- The head behind `m + 1` walls. -/
def past (m : Nat) (L : Tape) : Tape := passed m (app [true, true, true, true, false] L)

theorem enter_walls (m : Nat) (R : Tape) :
    Run (fun L => ⟨app cT L, rep (m + 1) wall R, .A⟩) (fun L => ⟨app cU (past m L), R, .A⟩) :=
  ⟨6 + m * 6, fun L => steps_seq trans (show steps 6 _ = some ⟨app cU (app [true, true, true, true, false] L), rep m wall R, .A⟩
    from rfl) (walls_right m _ R)⟩

/-- The walls are pushed over `x` pieces `010101`. -/
theorem pushes (m x : Nat) (R : Tape) : Run (fun L => ⟨app cU (past m L), rep x w6 R, .A⟩)
    (fun L => ⟨app cU (past m (rep (3 * x) [true, false] L)), R, .A⟩) := by
  induction x with
  | zero => exact ⟨0, fun _ => rfl⟩
  | succ x ih =>
    have s1 : Run (fun L => ⟨app cU (past m L), rep (x + 1) w6 R, .A⟩)
        (fun L => ⟨app cU (past m (app [true, false, true, false, true, false] L)), rep x w6 R, .A⟩) := ⟨_, fun L => push m L _⟩
    have h := s1.trans (ih.on (app [true, false, true, false, true, false]))
    have e : ∀ L : Tape, rep (3 * x) [true, false] (app [true, false, true, false, true, false] L) = rep (3 * (x + 1)) [true, false] L := by
      intro L; rw [show 3 * (x + 1) = 3 * x + 3 by omega, rep_add]; rfl
    simpa only [e] using h

/-- The way back over the walls and the token `x` they have left. -/
theorem way_back (m x y : Nat) {Z V : Tape} (h : Fronts m Z V) :
    Run (fun L => lcfg (past m (rep (3 * x) [true, false] L)) (rep (3 * y + 1) [true, false] Z) .A)
      (fun L => lcfg L (rep (3 * x + 1) [true, false] (app (tk (y + m)) V)) .A) := by
  obtain ⟨n, h⟩ := walls_back h y
  refine ⟨n + (3 + (3 * x + 1) * 2), fun L => ?_⟩
  rw [token_cells]
  exact steps_seq trans (h _) (last_pairs x L _)

theorem next_of_run {R W : Tape} {x : Nat}
    (h : Run (fun L => ⟨app cT L, R, .A⟩) (fun L => lcfg L (rep (3 * x + 1) [true, false] W) .A)) : Next R (app (tk x) W) :=
  ⟨_, h, token_cells x W⟩

theorem next_reg {R Z : Tape} {y : Nat} (h : Reg R y Z) : Next R (app (tk 0) (app (tk y) Z)) := by
  refine next_of_run (x := 0) ?_
  rw [token_cells]
  exact h.t

/-- `trip_walls`, or no wall. -/
theorem next_token (m x z : Nat) {R Z V : Tape} (h : Next R (app (tk z) Z)) (h' : Fronts m Z V) :
    Next (rep m wall (app (tk x) R)) (app (tk x) (app (tk (z + m)) V)) := by
  cases m with
  | zero =>
    cases h'
    have := next_tokens [x] h
    simp only [tT, List.append_nil] at this
    exact this
  | succ m => exact trip_walls m x z h h'

/-- Where the pushing ends: at the `0` of a wall `wallJ w`, or at the pairs `10` of a bad meeting. -/
theorem at_J (R : Tape) : Run (fun L => ⟨app cU L, app [false, false, true, false] R, .A⟩)
    (fun L => lcfg L (rep (3 * 0 + 1) [true, false] (app wall R)) .A) := ⟨7, fun _ => rfl⟩

theorem at_pairs (R : Tape) : Run (fun L => ⟨app cU L, app [true, false] R, .A⟩)
    (fun L => lcfg L (rep (3 * 0 + 1) [true, false] (app [false, true, false, false] R)) .A) := ⟨5, fun _ => rfl⟩

/-- What stands behind the walls ends the pushing: `(01)^(3w) 0` of a wall `wallJ w`. -/
theorem next_J (m w : Nat) {R V : Tape} (h : Fronts m (app wall R) V) :
    Next (rep m wall (wallJ w (app [false, true, false] R))) (app (tk w) (app (tk m) V)) := by
  apply next_of_run
  have e : rep m wall (wallJ w (app [false, true, false] R)) = rep (m + 1) wall (rep w w6 (app [false, false, true, false] R)) := by
    rw [wallJ, rep_app_comm]; rfl
  rw [e]
  have h2 := way_back m w 0 h
  rw [show 0 + m = m from Nat.zero_add m] at h2
  exact ((enter_walls m _).trans (pushes m w _)).trans (((at_J R).on _).trans h2)

/-- Walls in front of a bad meeting. -/
theorem next_wall_crash (m : Nat) {R Z V : Tape} {b : Nat} (hR : Reg R b Z) (h : Fronts m (ahead b Z) V) :
    Next (rep (m + 1) wall (ahead 0 R)) (app (tk 1) (app (tk m) V)) := by
  apply next_of_run
  have h2 := way_back m 1 0 h
  rw [show 0 + m = m from Nat.zero_add m] at h2
  let F := app [true, false, true, false] (pairs (3 * b) Z)
  have s1 := (turn_crash hR).u.on (past m)
  have s2 : Run (fun L => lcfg (past m L) (app [false, true, true, false] (mirrored b Z)) .C)
      (fun L => lcfg (app [true, true, true, true, false] L) (turned (m + 1) (app [true, false] (pairs (3 * b) Z))) .C) := by
    refine ⟨m * 8, fun L => ?_⟩
    have h := turned_left m 0 (app [true, true, true, true, false] L) (app [true, false] (pairs (3 * b) Z))
    rwa [show 0 + 1 + m = m + 1 by omega] at h
  have s3 : Run (fun L => lcfg (app [true, true, true, true, false] L) (turned (m + 1) (app [true, false] (pairs (3 * b) Z))) .C)
      (fun L => ⟨app cU (past m (app [true, false, true, false, true, false] L)), app [true, false] (pairs (3 * b) Z), .A⟩) :=
    Run.trans ⟨23, fun _ => rfl⟩ ⟨_, fun L => turned_right m _ _⟩
  exact ((((enter_walls m _).trans s1).trans s2).trans s3).trans (((at_pairs _).on _).trans h2)

/-- Before a bad meeting has written its token: `j` walls grow over `i` pieces `010101`. -/
theorem climb (i : Nat) (R : Tape) : ∀ j, Run (fun L => ⟨app cU (passed j (app [true, false] L)), rep i w6 R, .A⟩)
    (fun L => ⟨app cU (passed (j + i) (app [true, false] L)), R, .A⟩) := by
  induction i with
  | zero => intro j; exact ⟨0, fun _ => rfl⟩
  | succ i ih =>
    intro j
    have s1 : Run (fun L => ⟨app cU (passed j (app [true, false] L)), rep (i + 1) w6 R, .A⟩)
        (fun L => lcfg (app [true, false] L) (turned (j + 1) (rep i w6 R)) .C) := by
      refine ⟨19 + j * 8, fun L => ?_⟩
      have h := turned_left j 0 (app [true, false] L) (rep i w6 R)
      rw [show 0 + 1 + j = j + 1 by omega] at h
      exact steps_seq trans (turn _ _) h
    have s2 : Run (fun L => lcfg (app [true, false] L) (turned (j + 1) (rep i w6 R)) .C)
        (fun L => ⟨L, app [false, true] (turned (j + 1) (rep i w6 R)), .F⟩) := ⟨1, fun _ => rfl⟩
    rw [turned_walls] at s2
    have s3 : Run (fun L => ⟨L, rep (j + 2) wall (rep i w6 R), .F⟩)
        (fun L => ⟨app cU (passed (j + 1) (app [true, false] L)), rep i w6 R, .A⟩) :=
      Run.trans ⟨6, fun _ => rfl⟩ ⟨_, fun L => walls_right (j + 1) _ _⟩
    have h := (s1.trans s2).trans (s3.trans (ih (j + 1)))
    rwa [show j + 1 + i = j + (i + 1) by omega] at h

/-- **A bad meeting.** -/
theorem next_crash {R Z V : Tape} {b : Nat} (hR : Reg R b (app [false, true, false] Z)) (h : Fronts b (app wall Z) V) :
    Next (ahead 0 R) (app (tk (b + 1)) V) := by
  apply next_of_run
  have s1 : Run (fun L => ⟨app cT L, ahead 0 R, .A⟩)
      (fun L => ⟨app cU (app [true, false, true, false, true, false] L), app [false] (pairs (3 * b) (app [false, true, false] Z)), .A⟩) :=
    (Run.trans ⟨4, fun _ => rfl⟩ (hR.z.on (app cT))).trans ⟨36, fun _ => rfl⟩
  have e : app [false] (pairs (3 * b) (app [false, true, false] Z)) = rep b w6 (app [false, false, true, false] Z) := by
    rw [pairs, ← rep_six]
    exact rep_rotate b [false] [true, false, true, false, true, false] w6 rfl (app [false, true, false] Z)
  rw [e] at s1
  have s2 := (climb b (app [false, false, true, false] Z) 0).on (app [true, false, true, false])
  rw [Nat.zero_add] at s2
  obtain ⟨n, h⟩ := walls_back h 0
  rw [Nat.zero_add] at h
  have e3 : ∀ V : Tape, app [true, false, true, false, true, false] (rep (3 * b + 1) [true, false] V) = rep (3 * (b + 1) + 1) [true, false] V := by
    intro V; rw [show 3 * (b + 1) + 1 = 3 + (3 * b + 1) by omega, rep_add 3]; rfl
  have s3 : Run (fun L => ⟨app cU (passed b (app [true, false, true, false, true, false] L)), app [false, false, true, false] Z, .A⟩)
      (fun L => lcfg L (rep (3 * (b + 1) + 1) [true, false] V) .A) := by
    have s := ((at_J Z).on (fun L => passed b (app [true, false, true, false, true, false] L))).trans ⟨n, fun L => h _⟩
    have c : ∀ L Y : Tape, steps 6 (lcfg (app [true, false, true, false, true, false] L) (app [true, false] Y) .A)
        = some (lcfg L (app [true, false, true, false, true, false] (app [true, false] Y)) .A) := fun _ _ => rfl
    refine s.trans ⟨6, fun L => ?_⟩
    show steps 6 (lcfg _ (rep (3 * (0 + b) + 1) [true, false] V) .A) = _
    rw [Nat.zero_add, ← e3]; exact c L _
  exact (s1.trans s2).trans s3

/-! ## Any row of tokens and walls -/

inductive Piece
  | tok (j : Nat)
  | U
  | N (w : Nat)
  | G (w : Nat)
  | H
  | J (w : Nat)
  deriving DecidableEq, Repr

open Piece

abbrev Row := List Piece

def Piece.on : Piece → Tape → Tape
  | tok j, R => app (tk j) R
  | U, R => app wall R
  | N w, R => ahead w R
  | G w, R => mirrored w R
  | H, R => app wallH R
  | J w, R => wallJ w R

/-- The row in front of the tape `R`. -/
def Row.on : Row → Tape → Tape
  | [], R => R
  | p :: ps, R => p.on (Row.on ps R)

/-- What is known of the tape behind a row: its states, and what a visit does to a row in front of it (or `Front`), if the
rules for tokens and walls do not say it. -/
structure Ending (S : Type) where
  tape : S → Tape
  visit : Row → S → Option (Row × S)
  behind : Row → S → Option (Row × S)

structure Ending.Sound {S : Type} (X : Ending S) : Prop where
  visit : ∀ {R i a}, X.visit R i = some a → Next (R.on (X.tape i)) (a.1.on (X.tape a.2))
  behind : ∀ {R i a}, X.behind R i = some a → Front (R.on (X.tape i)) (a.1.on (X.tape a.2))

/-- How a row takes the head: `reg y Z` and `turn F` as in `Reg` and `Turn`, with the state of the rest. -/
inductive Info (S : Type)
  | reg (y : Nat) (Z : Row) (j : S)
  | turn (F : Row) (j : S)

/-- `010 V` becomes `010110 V`. -/
def bump : Row → Option Row
  | tok a :: R => some (G a :: R)
  | U :: R => some (H :: R)
  | N a :: R => some (J a :: R)
  | _ => none

def Info.front {S : Type} : Info S → Row × S
  | .reg y Z j => (N y :: Z, j)
  | .turn F j => (F, j)

/-- What the row makes of itself behind a wall that is ahead: `g` is `info`. -/
def follows {S : Type} (X : Ending S) (g : Row → S → Option (Info S)) (R : Row) (i : S) : Option (Row × S) :=
  ((g R i).map Info.front).or (X.behind R i)

/-- What `m` walls in a row make of the row behind them, one after the other. -/
def frontsOf {S : Type} (X : Ending S) (g : Row → S → Option (Info S)) : Nat → Row → S → Option (Row × S)
  | 0, R, i => some (R, i)
  | m + 1, R, i => (follows X g R i).bind fun a => frontsOf X g m a.1 a.2

/-- The walls `U` in front, and the rest. -/
def walls : Row → Nat × Row
  | U :: R => ((walls R).1 + 1, (walls R).2)
  | R => (0, R)

mutual

def info {S : Type} (X : Ending S) : Nat → Row → S → Option (Info S)
  | 0, _, _ => none
  | f + 1, R, i =>
    match R with
    | tok 0 :: R => (trip X f R i).bind fun a => match a with
      | (tok y :: Z, j) => some (.reg y Z j)
      | _ => none
    | tok (x + 1) :: R => some (.turn (U :: tok x :: R) i)
    | U :: R => (info X f R i).bind fun a => match a with
      | .reg y Z j => (follows X (info X f) Z j).map fun b => .reg (y + 1) b.1 b.2
      | .turn F j => some (.turn (U :: F) j)
    | N 0 :: R => (info X f R i).map fun a => match a with
      | .reg y Z j => .turn (G y :: Z) j
      | .turn F j => .reg 0 F j
    | N (w + 1) :: R => (follows X (info X f) R i).map fun a => .reg (w + 1) a.1 a.2
    | G w :: R => some (.reg 0 (N w :: R) i)
    | H :: R => some (.reg 0 (tok 0 :: R) i)
    | J 0 :: R => (bump R).map fun Z => .reg 0 Z i
    | J (w + 1) :: R => some (.turn (U :: J w :: R) i)
    | [] => none

/-- One visit: the row afterwards, and the state of the rest. -/
def trip {S : Type} (X : Ending S) : Nat → Row → S → Option (Row × S)
  | 0, _, _ => none
  | f + 1, R, i =>
    (show Option (Row × S) from match walls R with
    | (0, []) => none
    | (0, tok x :: R) => (trip X f R i).map fun a => (tok x :: a.1, a.2)
    | (m, S) => (info X f R i).bind fun a => match a, m, S with
      | .reg y Z j, _, _ => some (tok 0 :: tok y :: Z, j)
      | .turn _ _, m, tok x :: R => (trip X f R i).bind fun a => match a with
        | (tok z :: Z, j) => (frontsOf X (info X f) m Z j).map fun a => (tok x :: tok (z + m) :: a.1, a.2)
        | _ => none
      | .turn _ _, m, J w :: R => (bump R).bind fun Z =>
        (frontsOf X (info X f) m Z i).map fun a => (tok w :: tok m :: a.1, a.2)
      | .turn _ _, m, N 0 :: R => (info X f R i).bind fun a => match a, m with
        | .reg b Z j, 0 => (bump Z).bind fun Z => (frontsOf X (info X f) b Z j).map fun a => (tok (b + 1) :: a.1, a.2)
        | .reg b Z j, m + 1 => (frontsOf X (info X f) m (N b :: Z) j).map fun a => (tok 1 :: tok m :: a.1, a.2)
        | _, _ => none
      | _, _, _ => none).or (X.visit R i)

end

/-- What `info` says is right, for the rest `X`. -/
def Info.Holds {S : Type} (X : Ending S) (R : Tape) : Info S → Prop
  | .reg y Z j => Reg R y (Z.on (X.tape j))
  | .turn F j => Turn R (F.on (X.tape j))

theorem Info.Holds.front {S : Type} {X : Ending S} {R : Tape} {a : Info S} (h : a.Holds X R) :
    Front R (a.front.1.on (X.tape a.front.2)) := by
  cases a with
  | reg y Z j => exact Reg.front h
  | turn F j => exact Turn.front h

theorem follows_sound {S : Type} {X : Ending S} (hX : X.Sound) {g : Row → S → Option (Info S)}
    (hg : ∀ R i a, g R i = some a → a.Holds X (Row.on R (X.tape i))) {R : Row} {i : S} {a : Row × S}
    (h : follows X g R i = some a) : Front (R.on (X.tape i)) (a.1.on (X.tape a.2)) := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (hg _ _ _ hb).front
  · exact hX.behind h

theorem frontsOf_sound {S : Type} {X : Ending S} (hX : X.Sound) {g : Row → S → Option (Info S)}
    (hg : ∀ R i a, g R i = some a → a.Holds X (Row.on R (X.tape i))) (m : Nat) : ∀ (R : Row) (i : S) (a : Row × S),
    frontsOf X g m R i = some a → Fronts m (R.on (X.tape i)) (a.1.on (X.tape a.2)) := by
  induction m with
  | zero => intro R i a h; cases h; exact .zero _
  | succ m ih =>
    intro R i a h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact .succ (follows_sound hX hg hb) (ih _ _ _ h)

theorem walls_on (R : Row) (T : Tape) : R.on T = rep (walls R).1 wall ((walls R).2.on T) := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    cases p with
    | U => show app wall (Row.on R T) = app wall (rep (walls R).1 wall _); rw [ih]; rfl
    | _ => rfl

theorem bump_on {R Z : Row} (h : bump R = some Z) (T : Tape) : ∃ V, R.on T = app [false, true, false] V ∧ Z.on T = app wall V := by
  unfold bump at h
  split at h <;> cases h
  · exact ⟨_, token_cells _ _, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · rename_i a R
    refine ⟨app [false] (rep (3 * a) [true, false] (Row.on R T)), rfl, ?_⟩
    show app wall (rep a w6 (app [false] _)) = _
    rw [← rep_six, ← rep_rotate a [false] [true, false, true, false, true, false] w6 rfl]

theorem sound {S : Type} {X : Ending S} (hX : X.Sound) (f : Nat) :
    (∀ R i a, info X f R i = some a → a.Holds X (Row.on R (X.tape i))) ∧
    (∀ R i a, trip X f R i = some a → Next (Row.on R (X.tape i)) (Row.on a.1 (X.tape a.2))) := by
  induction f with
  | zero => exact ⟨fun _ _ _ h => by simp [info] at h, fun _ _ _ h => by simp [trip] at h⟩
  | succ f ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have first : ∀ R i a, info X (f + 1) R i = some a → a.Holds X (Row.on R (X.tape i)) := by
      intro R i a h
      rw [info.eq_def] at h
      dsimp only at h
      split at h
      · obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        split at h <;> cases h
        exact reg_token (ih2 _ _ _ hb)
      · cases h
        rename_i x R
        have e : app (tk (x + 1)) (Row.on R (X.tape i)) = app w6 (app (tk x) (Row.on R (X.tape i))) := by
          simp only [tk, pw, List.append_assoc, app_app]
        show Turn (app (tk (x + 1)) _) _
        rw [e]
        exact turn_take _
      · obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact reg_wall (ih1 _ _ _ hb) (follows_sound hX ih1 hc)
        · cases h
          exact turn_wall (ih1 _ _ _ hb)
      · obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
        cases b <;> cases h
        · exact turn_crash (ih1 _ _ _ hb)
        · exact reg_ahead_zero (ih1 _ _ _ hb)
      · obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact reg_ahead _ (follows_sound hX ih1 hb)
      · cases h; exact reg_mirrored _ _
      · cases h; exact reg_H _
      · obtain ⟨Z, hZ, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨V, e1, e2⟩ := bump_on hZ (X.tape i)
        show Reg (wallJ 0 _) 0 _
        rw [e1, e2]
        exact reg_J V
      · cases h; exact turn_wall (turn_take _)
      · cases h
    refine ⟨first, ?_⟩
    intro R i a h
    rw [trip.eq_def] at h
    dsimp only at h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    case inr => exact hX.visit h
    have hw := walls_on R (X.tape i)
    split at h
    · cases h
    · rename_i x S e
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      rw [hw, e]
      have := next_tokens [x] (ih2 _ _ _ hb)
      simp only [tT, List.append_nil] at this
      exact this
    · rename_i m S _ _ e
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have hb := ih1 _ _ _ hb
      rw [e] at hw
      dsimp only at hw
      split at h
      · cases h
        exact next_reg hb
      · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          rw [hw]
          exact next_token _ _ _ (ih2 _ _ _ hc) (frontsOf_sound hX ih1 _ _ _ _ hd)
        · cases h
      · obtain ⟨Z, hZ, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨V, e1, e2⟩ := bump_on hZ (X.tape i)
        have hd := frontsOf_sound hX ih1 _ _ _ _ hd
        rw [e2] at hd
        rw [hw]
        show Next (rep _ wall (wallJ _ _)) _
        rw [e1]
        exact next_J _ _ hd
      · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
        have hc := ih1 _ _ _ hc
        split at h
        · obtain ⟨Z, hZ, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          obtain ⟨V, e1, e2⟩ := bump_on hZ (X.tape _)
          have hd := frontsOf_sound hX ih1 _ _ _ _ hd
          rw [e2] at hd
          have hc : Reg _ _ _ := hc
          rw [e1] at hc
          rw [hw]
          exact next_crash hc hd
        · obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          rw [hw]
          exact next_wall_crash _ hc (frontsOf_sound hX ih1 _ _ _ _ hd)
        · cases h
      · cases h

/-- **One visit to any row of tokens and walls**, with a rest behind it. -/
theorem trip_sound {S : Type} {X : Ending S} (hX : X.Sound) {f : Nat} {i j : S} {R R' : Row}
    (h : trip X f R i = some (R', j)) : Next (R.on (X.tape i)) (R'.on (X.tape j)) :=
  (sound hX f).2 R i _ h

/-- A rest of which nothing is known but its sequence `Y 0, Y 1, ...` of visits. -/
def unknown (Y : Nat → Tape) : Ending Nat where
  tape := Y
  visit R i := match R with
    | [] => some ([], i + 1)
    | _ => none
  behind _ _ := none

theorem unknown_sound {Y : Nat → Tape} (hY : ∀ i, Next (Y i) (Y (i + 1))) : (unknown Y).Sound where
  visit := by
    intro R i a h
    cases R with
    | nil => cases h; exact hY i
    | cons p R => cases h
  behind h := by cases h

#print axioms trip_sound

end H124153

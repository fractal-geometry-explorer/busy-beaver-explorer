import Machine

/-!
# One cycle with any row of walls left of the runner (twin: written by
`holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py/rowgen.py` from that folder's Row.lean)

`py/` has the particle rules for one wall at a time (`Cycles.lean`); here the walls left of the first runner (the
*active row*) are an arbitrary list, and one cycle is proved for all of them at once.  This is the fact the emission
map of README.md ("Exact emission map") rests on: active walls do not see each other, each one flips and drifts
on its own (a 1-wall becomes a 5-wall one block further left, a 5-wall becomes a 1-wall and one background block
appears behind it), and the runner moves one block per cycle.

Cells: `D` = `1110`; a *segment* `(k, w)` is `D^(k+1)` followed by a wall, `10` (w = false, a 1-wall) or `111110`
(w = true, a 5-wall).  At a sweep start the head is in A (this table's F) on the second cell of the gadget; the gadget's last four
cells `1110` are the first `D` of the first segment, so a row `4 D^a w ...` has first segment `(a, w)`, and a later
wall at block gap g ≥ 1 from the previous one is the segment `(g - 1, w)`.

Proof: the rightward pass crosses each segment in A and leaves a fixed word behind (`right_row`), the turn at the
runner is a local computation (`hloc`, any lemma that does not look left of its start), the leftward pass crosses
each segment in E (`left_row`, by induction on the row), and the words left behind are put back into block form
by rotating `1101` into `1110` (`canon_row`).  Kernel only.
-/

namespace H42815

open TM

/-- The left side at a sweep start: the gadget's first cell, then blank. -/
def G0 : Tape := cons true (cons false (cons false blank))

def Dw : List Bool := [true, true, true, false]
def Dl : List Bool := [true, true, false, true]

/-- The wall's cells: `10` or `111110`. -/
def wc : Bool → List Bool
  | false => [true, false]
  | true => [true, true, true, true, true, false]

/-- What the rightward pass leaves on the left side for a wall (nearest cell first). -/
def wr : Bool → List Bool
  | false => [true, true]
  | true => [true, true, true, false, true, false]

/-- A segment `D^(k+1) w` in front of `X`. -/
def segT (k : Nat) (w : Bool) (X : Tape) : Tape := rep (k + 1) Dw (app (wc w) X)

/-- A row of segments in front of `X`. -/
def rowT : List (Nat × Bool) → Tape → Tape
  | [], X => X
  | (k, w) :: W, X => segT k w (rowT W X)

/-- The left side after the rightward pass over a row. -/
def rowR : List (Nat × Bool) → Tape → Tape
  | [], L => L
  | (k, w) :: W, L => rowR W (app (wr w) (rep (k + 1) Dw L))

/-- What the leftward pass leaves of a segment (the cells after the head's cell). -/
def limg (k : Nat) : Bool → Tape → Tape
  | false, Y => rep k Dl (app [true, true, true, true, false, true] Y)
  | true, Y => rep (k + 1) Dl (app [false, true, true, true, false, true] Y)

def rowL : List (Nat × Bool) → Tape → Tape
  | [], Y => Y
  | (k, w) :: W, Y => limg k w (rowL W Y)

def costR : List (Nat × Bool) → Nat
  | [] => 0
  | (k, w) :: W => (k + 1) * 6 + (if w then 10 else 2) + costR W

def costL : List (Nat × Bool) → Nat
  | [] => 0
  | (k, w) :: W => (if w then (k + 1) * 4 + 6 else k * 4 + 6) + costL W

theorem r_D (L R : Tape) : steps 6 ⟨app [] L, app Dw R, .A⟩ = some ⟨app [] (app Dw L), R, .A⟩ := rfl
theorem r_w1 (L R : Tape) : steps 2 ⟨L, app (wc false) R, .A⟩ = some ⟨app (wr false) L, R, .A⟩ := rfl
theorem r_w5 (L R : Tape) : steps 10 ⟨L, app (wc true) R, .A⟩ = some ⟨app (wr true) L, R, .A⟩ := rfl
theorem l_D (L R : Tape) : steps 4 ⟨app Dw L, app [false] R, .E⟩ = some ⟨L, app [false] (app Dl R), .E⟩ := rfl
theorem l_w1 (L Y : Tape) :
    steps 6 ⟨app (wr false) (app Dw L), cons false Y, .E⟩ = some ⟨L, cons false (app [true, true, true, true, false, true] Y), .E⟩ := rfl
theorem l_w5 (L Y : Tape) :
    steps 6 ⟨app (wr true) L, cons false Y, .E⟩ = some ⟨L, cons false (app [false, true, true, true, false, true] Y), .E⟩ := rfl
theorem gad_end (Z : Tape) : steps 6 ⟨G0, cons false Z, .E⟩ = some ⟨G0, cons true Z, .A⟩ := rfl

/-- Rightward pass over one segment. -/
theorem right_seg (k : Nat) (w : Bool) (L X : Tape) :
    steps ((k + 1) * 6 + (if w then 10 else 2)) ⟨L, segT k w X, .A⟩ = some ⟨app (wr w) (rep (k + 1) Dw L), X, .A⟩ := by
  have h0 := cross_r trans (u := []) r_D (k + 1) L (app (wc w) X)
  simp only [app_nil] at h0
  cases w with
  | false => exact steps_seq trans h0 (r_w1 _ X)
  | true => exact steps_seq trans h0 (r_w5 _ X)

theorem right_row : ∀ (W : List (Nat × Bool)) (L X : Tape),
    steps (costR W) ⟨L, rowT W X, .A⟩ = some ⟨rowR W L, X, .A⟩
  | [], L, X => rfl
  | (k, w) :: W, L, X => by
    show steps ((k + 1) * 6 + (if w then 10 else 2) + costR W) ⟨L, segT k w (rowT W X), .A⟩ = some ⟨rowR W (app (wr w) (rep (k + 1) Dw L)), X, .A⟩
    exact steps_seq trans (right_seg k w L (rowT W X)) (right_row W _ X)

/-- Leftward pass over one segment. -/
theorem left_seg (k : Nat) (w : Bool) (L Y : Tape) :
    steps (if w then (k + 1) * 4 + 6 else k * 4 + 6) ⟨app (wr w) (rep (k + 1) Dw L), cons false Y, .E⟩
      = some ⟨L, cons false (limg k w Y), .E⟩ := by
  cases w with
  | false =>
    have h1 := l_w1 (rep k Dw L) Y
    have h2 := cross_l trans (u := [false]) l_D k L (app [true, true, true, true, false, true] Y)
    exact steps_congr trans (by simp; omega) (steps_seq trans h1 h2)
  | true =>
    have h1 := l_w5 (rep (k + 1) Dw L) Y
    have h2 := cross_l trans (u := [false]) l_D (k + 1) L (app [false, true, true, true, false, true] Y)
    exact steps_congr trans (by simp; omega) (steps_seq trans h1 h2)

theorem left_row : ∀ (W : List (Nat × Bool)) (L Y : Tape),
    steps (costL W) ⟨rowR W L, cons false Y, .E⟩ = some ⟨L, cons false (rowL W Y), .E⟩
  | [], L, Y => rfl
  | (k, w) :: W, L, Y => by
    show steps ((if w then (k + 1) * 4 + 6 else k * 4 + 6) + costL W) ⟨rowR W (app (wr w) (rep (k + 1) Dw L)), cons false Y, .E⟩
      = some ⟨L, cons false (limg k w (rowL W Y)), .E⟩
    rw [Nat.add_comm]
    exact steps_seq trans (left_row W _ Y) (left_seg k w L _)

/-- **One cycle over any active row.**  `hloc` is the turn at the first runner: from the start of `X` in F back to
the start of `X` in D, for every left side (it never looks left of `X`). -/
theorem sweep (W : List (Nat × Bool)) {n : Nat} {X Y : Tape}
    (hloc : ∀ L : Tape, steps n ⟨L, X, .A⟩ = some ⟨L, cons false Y, .E⟩) :
    steps (costR W + n + costL W + 6) ⟨G0, rowT W X, .A⟩ = some ⟨G0, cons true (rowL W Y), .A⟩ :=
  steps_seq trans (steps_seq trans (steps_seq trans (right_row W G0 X) (hloc _)) (left_row W G0 Y)) (gad_end _)

/-! ## Back to block form -/

/-- One step of the row: a 1-wall moves one block left and becomes a 5-wall, a 5-wall becomes a 1-wall with a
new background block behind it (`e` = 1: one such block is carried into this segment). -/
def stepW : Nat → List (Nat × Bool) → List (Nat × Bool)
  | _, [] => []
  | e, (k, false) :: W => (k + e - 1, true) :: stepW 0 W
  | e, (k, true) :: W => (k + e, false) :: stepW 1 W

def carry : Nat → List (Nat × Bool) → Nat
  | e, [] => e
  | _, (_, false) :: W => carry 0 W
  | _, (_, true) :: W => carry 1 W

/-- Every 1-wall has at least one background block in front of it after the carry (it does not touch the wall or
gadget to its left after moving). -/
def okW : Nat → List (Nat × Bool) → Prop
  | _, [] => True
  | e, (k, false) :: W => 1 ≤ k + e ∧ okW 0 W
  | _, (_, true) :: W => okW 1 W

theorem rot (k : Nat) (Y : Tape) : cons true (rep k Dl Y) = rep k Dw (cons true Y) := by
  have := rep_rotate k [true] Dl Dw (by decide) Y
  simpa [app] using this

theorem canon_row : ∀ (W : List (Nat × Bool)) (e : Nat) (Y : Tape), okW e W →
    rep e Dw (cons true (rowL W Y)) = rowT (stepW e W) (rep (carry e W) Dw (cons true Y))
  | [], e, Y, _ => rfl
  | (k, false) :: W, e, Y, h => by
    obtain ⟨hk, hW⟩ := h
    have ih := canon_row W 0 Y hW
    simp only [rep_zero] at ih
    show rep e Dw (cons true (rep k Dl (app [true, true, true, true, false, true] (rowL W Y))))
      = segT (k + e - 1) true (rowT (stepW 0 W) (rep (carry 0 W) Dw (cons true Y)))
    rw [rot, ← ih, ← rep_add]
    have e2 : e + k = (k + e - 1) + 1 := by omega
    rw [e2]; rfl
  | (k, true) :: W, e, Y, h => by
    have ih := canon_row W 1 Y h
    show rep e Dw (cons true (rep (k + 1) Dl (app [false, true, true, true, false, true] (rowL W Y))))
      = segT (k + e) false (rowT (stepW 1 W) (rep (carry 1 W) Dw (cons true Y)))
    rw [rot, ← ih, ← rep_add]
    have e2 : e + (k + 1) = (k + e) + 1 := by omega
    rw [e2]; rfl

/-! ## The runner moves while any row of walls drifts -/

theorem runner_turn (c b : Nat) (R : Tape) (L : Tape) :
    steps ((c + 1) * 6 + 8 + (c + 1) * 4) ⟨L, rep (c + 1) Dw (app [true, true, false] (rep (b + 1) Dw R)), .A⟩
      = some ⟨L, cons false (rep (c + 1) Dl (app [true, true, false, true, true, false] (rep b Dw R))), .E⟩ := by
  have h0 := cross_r trans (u := []) r_D (c + 1) L (app [true, true, false] (rep (b + 1) Dw R))
  simp only [app_nil] at h0
  have h1 : steps 8 ⟨rep (c + 1) Dw L, app [true, true, false] (rep (b + 1) Dw R), .A⟩
      = some ⟨rep (c + 1) Dw L, cons false (app [true, true, false, true, true, false] (rep b Dw R)), .E⟩ := rfl
  have h2 := cross_l trans (u := [false]) l_D (c + 1) L (app [true, true, false, true, true, false] (rep b Dw R))
  exact steps_seq trans (steps_seq trans h0 h1) h2

/-- **Row rule.**  `4 [row W] D^c 2 D^(b+1) R` ⟶ `4 [row stepW 0 W] D^(c+1+carry) 2 D^b R` in one cycle, for every
row of walls in which no 1-wall would touch its left neighbour after moving. -/
theorem row_runner_step (W : List (Nat × Bool)) (c b : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + ((c + 1) * 6 + 8 + (c + 1) * 4) + costL W + 6)
      ⟨G0, rowT W (rep (c + 1) Dw (app [true, true, false] (rep (b + 1) Dw R))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + (c + 2)) Dw (app [true, true, false] (rep b Dw R))), .A⟩ := by
  have h := sweep W (runner_turn c b R)
  have hc := canon_row W 0 (rep (c + 1) Dl (app [true, true, false, true, true, false] (rep b Dw R))) hW
  simp only [rep_zero] at hc
  rw [hc] at h
  have e : cons true (rep (c + 1) Dl (app [true, true, false, true, true, false] (rep b Dw R)))
      = rep (c + 2) Dw (app [true, true, false] (rep b Dw R)) := by
    rw [rot]
    show rep (c + 1) Dw (app Dw (app [true, true, false] (rep b Dw R))) = _
    rw [rep_app_comm]
  rw [e, ← rep_add] at h
  exact h

/-! ## Every runner rule, with any active row -/

/-- The general form: `4 [row W] D^c U` where the turn over `U` is local. -/
theorem row_rule (W : List (Nat × Bool)) (c : Nat) {n : Nat} {U V : Tape} (hW : okW 0 W)
    (hloc : ∀ L : Tape, steps n ⟨L, U, .A⟩ = some ⟨L, cons false V, .E⟩) :
    steps (costR W + (c * 6 + n + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw U), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (cons true V)), .A⟩ := by
  have hl : ∀ L : Tape, steps (c * 6 + n + c * 4) ⟨L, rep c Dw U, .A⟩ = some ⟨L, cons false (rep c Dl V), .E⟩ := by
    intro L
    have h0 := cross_r trans (u := []) r_D c L U
    simp only [app_nil] at h0
    have h2 := cross_l trans (u := [false]) l_D c L V
    exact steps_seq trans (steps_seq trans h0 (hloc _)) h2
  have h := sweep W hl
  have hc := canon_row W 0 (rep c Dl V) hW
  simp only [rep_zero] at hc
  rw [hc, rot, ← rep_add] at h
  exact h

/-- Runner hits a 1-wall: `4 [W] D^c 2 1 D^b R` ⟶ `4 [W'] D^(c+carry) 0 D^b R` (blocks; c ≥ 1 counts the runner's gap). -/
theorem row_runner_hits_1 (W : List (Nat × Bool)) (c : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + (c * 6 + 8 + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw (app [true, true, false, true, false] (app Dw R))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (app Dw (app [false] (app Dw R)))), .A⟩ :=
  row_rule W c hW (fun _ => rfl)

/-- Runner hits a 5-wall: `... D^c 2 5 D R` ⟶ `... D^(c+carry) D 4 D R`. -/
theorem row_runner_hits_5 (W : List (Nat × Bool)) (c : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + (c * 6 + 8 + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw (app [true, true, false, true, true, true, true, true, false] (app Dw R))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (app Dw (app [true, true, true, true, false] (app Dw R)))), .A⟩ :=
  row_rule W c hW (fun _ => rfl)

/-- Two runners merge: `... D^c 2 2 D R` ⟶ `... D^(c+carry) D 1 D R`. -/
theorem row_runners_merge (W : List (Nat × Bool)) (c : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + (c * 6 + 8 + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw (app [true, true, false, true, true, false] (app Dw R))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (app Dw (app [true, false] (app Dw R)))), .A⟩ :=
  row_rule W c hW (fun _ => rfl)

/-- The runner leaves a 1-wall: `... D^c D 0 D R` ⟶ `... D^(c+carry) 5 2 R` (the wall, now a 5, joins the row). -/
theorem row_runner_leaves_1 (W : List (Nat × Bool)) (c : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + (c * 6 + 12 + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw (app [true, true, true, false, false] (app Dw R))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (app (wc true) (app [true, true, false] R))), .A⟩ :=
  row_rule W c hW (fun _ => rfl)

/-- The runner leaves a 5-wall: `... D^c 4 D D R` ⟶ `... D^(c+carry) 1 D 2 D R`. -/
theorem row_runner_leaves_5 (W : List (Nat × Bool)) (c : Nat) (R : Tape) (hW : okW 0 W) :
    steps (costR W + (c * 6 + 14 + c * 4) + costL W + 6) ⟨G0, rowT W (rep c Dw (app [true, true, true, true, false] (app Dw (app Dw R)))), .A⟩
      = some ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c) Dw (app [true, false] (app Dw (app [true, true, false] (app Dw R))))), .A⟩ :=
  row_rule W c hW (fun _ => rfl)

/-! ## The left end absorbing a wall, with any active row

A wall that reaches the gadget is absorbed in three cycles (`4 1` → `6` → `2` → `3`), then the gadget emits a
runner (`3` → `4 2`).  The three absorbing cycles sweep the whole active row like any other cycle. -/

theorem g6_end (Z : Tape) : steps 12 ⟨app (wr true) G0, cons false Z, .E⟩ = some ⟨G0, cons true (app [false, true, true, true, false, true] Z), .A⟩ := rfl
theorem g2_end (Z : Tape) : steps 15 ⟨app (wr false) G0, cons false Z, .E⟩ = some ⟨G0, app [true, true, false] (cons true Z), .A⟩ := rfl

/-- The pass over the row and the turn, from any left side. -/
theorem pass (W : List (Nat × Bool)) (c : Nat) {n : Nat} {U V : Tape}
    (hloc : ∀ L : Tape, steps n ⟨L, U, .A⟩ = some ⟨L, cons false V, .E⟩) (L : Tape) :
    steps (costR W + (c * 6 + n + c * 4) + costL W) ⟨L, rowT W (rep c Dw U), .A⟩ = some ⟨L, cons false (rowL W (rep c Dl V)), .E⟩ := by
  have hl : ∀ L : Tape, steps (c * 6 + n + c * 4) ⟨L, rep c Dw U, .A⟩ = some ⟨L, cons false (rep c Dl V), .E⟩ := by
    intro L
    have h0 := cross_r trans (u := []) r_D c L U
    simp only [app_nil] at h0
    have h2 := cross_l trans (u := [false]) l_D c L V
    exact steps_seq trans (steps_seq trans h0 (hloc _)) h2
  exact steps_seq trans (steps_seq trans (right_row W L _) (hl _)) (left_row W L _)

/-- A 1-wall touching the gadget is taken in: `4 1 [W] D^c U` ⟶ `6 [W'] D^(c+carry) U'`. -/
theorem row_absorb (W : List (Nat × Bool)) (c : Nat) {n : Nat} {U V : Tape} (hW : okW 0 W)
    (hloc : ∀ L : Tape, steps n ⟨L, U, .A⟩ = some ⟨L, cons false V, .E⟩) :
    steps (costR ((0, false) :: W) + (c * 6 + n + c * 4) + costL ((0, false) :: W) + 6) ⟨G0, rowT ((0, false) :: W) (rep c Dw U), .A⟩
      = some ⟨G0, app (wc true) (rowT (stepW 0 W) (rep (carry 0 W + c) Dw (cons true V))), .A⟩ := by
  have h := steps_seq trans (pass ((0, false) :: W) c hloc G0) (gad_end _)
  have hc := canon_row W 0 (rep c Dl V) hW
  simp only [rep_zero] at hc
  have e : cons true (rowL ((0, false) :: W) (rep c Dl V)) = app (wc true) (cons true (rowL W (rep c Dl V))) := rfl
  rw [e, hc, rot, ← rep_add] at h
  exact h

/-- Gadget 6: `6 [W] D^c U` ⟶ `2 D [W'] ...` (the extra block is carried into the row). -/
theorem row_gadget_6 (W : List (Nat × Bool)) (c : Nat) {n : Nat} {U V : Tape} (hW : okW 1 W)
    (hloc : ∀ L : Tape, steps n ⟨L, U, .A⟩ = some ⟨L, cons false V, .E⟩) :
    steps (10 + (costR W + (c * 6 + n + c * 4) + costL W) + 12) ⟨G0, app (wc true) (rowT W (rep c Dw U)), .A⟩
      = some ⟨G0, app [true, false] (rowT (stepW 1 W) (rep (carry 1 W + c) Dw (cons true V))), .A⟩ := by
  have h := steps_seq trans (steps_seq trans (r_w5 G0 _) (pass W c hloc _)) (g6_end _)
  have hc := canon_row W 1 (rep c Dl V) hW
  have e : cons true (app [false, true, true, true, false, true] (rowL W (rep c Dl V)))
      = app [true, false] (rep 1 Dw (cons true (rowL W (rep c Dl V)))) := rfl
  rw [e, hc, rot, ← rep_add] at h
  exact h

/-- Gadget 2: `2 [W] D^c U` ⟶ `3 [W'] ...` (the tape grows by one cell on the left). -/
theorem row_gadget_2 (W : List (Nat × Bool)) (c : Nat) {n : Nat} {U V : Tape} (hW : okW 0 W)
    (hloc : ∀ L : Tape, steps n ⟨L, U, .A⟩ = some ⟨L, cons false V, .E⟩) :
    steps (2 + (costR W + (c * 6 + n + c * 4) + costL W) + 15) ⟨G0, app (wc false) (rowT W (rep c Dw U)), .A⟩
      = some ⟨G0, app [true, true, false] (rowT (stepW 0 W) (rep (carry 0 W + c) Dw (cons true V))), .A⟩ := by
  have h := steps_seq trans (steps_seq trans (r_w1 G0 _) (pass W c hloc _)) (g2_end _)
  have hc := canon_row W 0 (rep c Dl V) hW
  simp only [rep_zero] at hc
  rw [hc, rot, ← rep_add] at h
  exact h

/-- Gadget 3 emits a runner: `3 D Z` ⟶ `4 2 Z`, for every tape `Z` (no sweep). -/
theorem gadget_emit_any (Z : Tape) :
    steps 14 ⟨G0, app [true, true, false] (app Dw Z), .A⟩ = some ⟨G0, app Dw (app [true, true, false] Z), .A⟩ := rfl

end H42815
